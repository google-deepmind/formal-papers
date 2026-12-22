module

public import PaperLib.InformationTheory.ChannelCapacity.CausalState
public import Mathlib.Data.ZMod.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fintype.EquivFin
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Causal Encoder Purification, 2-Universal Linear Hashing, and Slepian–Wolf Binning

Purification of randomized causal-state encoders into deterministic function-valued encoders
(`exists_detCausalEncoder_of_causalState`), binary vector embeddings of finite alphabets
(`bitVecEmbed`, `blockBitVecEmbed`), pairwise collision invariance of random binary matrices
`linearHash A v = A *ᵥ v` over `ZMod 2` (`linearHash_collision_prob`), Slepian–Wolf typical-set
binning error bounds (`exists_linearHash_slepianWolf_error_le`), and Rényi-2 leftover conditional
entropy bounds (`pmfRenyiTwo_le_entropyBits`, `exists_linearHash_condEntropy_ge`).

## Main declarations

- `InformationTheory.exists_detCausalEncoder_of_causalState`: purification of an arbitrary
  causal encoder `(pU, pX)` onto `U' = U × (S → X)` preserving `I_2(X, S; Y)` and nondecreasing
  `I_2(U; Y)`.
- `InformationTheory.bitVecEmbed`, `InformationTheory.blockBitVecEmbed`,
  `InformationTheory.linearHash`, `InformationTheory.linearHash_def`,
  `InformationTheory.linearHash_apply`, `InformationTheory.linearHash_collision_prob`.
- `InformationTheory.exists_linearHash_slepianWolf_error_le`: existence of a binary parity-check
  matrix and decoder achieving error probability at most `P(Eᶜ) + K · 2^(-r)` when every
  `z`-fiber of `E` has cardinality at most `K`.
- `InformationTheory.pmfRenyiTwo_le_entropyBits`,
  `InformationTheory.exists_linearHash_condEntropy_ge`,
  `InformationTheory.exists_linearHash_condEntropy_ge_of_le_one`: base-2 Rényi-2 lower bound on
  Shannon entropy and leftover conditional entropy lower bounds under 2-universal linear hashing.
- `InformationTheory.exists_causalStateHash_witness`: non-vacuity and sharpness witness on `Bool`.

## References

* Omur Ozel, Aylin Yener, Sennur Ulukus, *State Amplification and Masking While Timely
  Updating*, arXiv:2202.11682 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

private lemma tsum_fintype_uncond {α β : Type*} [Fintype α] [AddCommMonoid β] [TopologicalSpace β]
    (f : α → β) : (∑' a, f a) = ∑ a : α, f a :=
  tsum_fintype (L := SummationFilter.unconditional α) f

private lemma pmf_map_snd_apply_sum {S Z : Type*} [Fintype S] [Finite Z]
    (Q : PMF (S × Z)) (z : Z) : Q.map Prod.snd z = ∑ s : S, Q (s, z) := by
  classical
  let _ : Fintype Z := Fintype.ofFinite Z
  rw [PMF.map_apply, tsum_fintype_uncond, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single z]
  · simp
  · intro z' _ hz'; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hz'
  · intro hmem; exact False.elim (hmem (Finset.mem_univ z))

/-! ### 1. Purification of Causal-State Encoders -/

section Purification

universe u₁ u₂ u₃ u₄

/-- Every randomized causal encoder `(pU, pX)` can be purified on the finite auxiliary alphabet
`U' = U × (S → X)` with deterministic encoder `pX' (u, f) s = PMF.pure (f s)` such that
`IsDetCausalEncoder pX'`, `I_2(U; Y) ≤ I_2(U'; Y)`, and `I_2(X, S; Y)` is unchanged. -/
theorem exists_detCausalEncoder_of_causalState
    {S : Type u₁} {U : Type u₂} {X : Type u₃} {Y : Type u₄}
    [Fintype S] [Fintype U] [Fintype X] [Fintype Y]
    (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y) :
    ∃ (U' : Type (max u₂ (max u₁ u₃))) (_ : Fintype U') (pU' : PMF U') (pX' : U' → S → PMF X),
      IsDetCausalEncoder pX' ∧
      causalMessageMutualInfoBits pS pU pX pY ≤ causalMessageMutualInfoBits pS pU' pX' pY ∧
      causalJointInputStateMutualInfoBits pS pU' pX' pY =
        causalJointInputStateMutualInfoBits pS pU pX pY := by
  classical
  let U' : Type (max u₂ (max u₁ u₃)) := U × (S → X)
  let pU' : PMF U' := pU.bind fun u ↦ (PMF.pi fun s : S ↦ pX u s).map fun f ↦ (u, f)
  let pX' : U' → S → PMF X := fun u' s ↦ PMF.pure (u'.2 s)
  have hpU'_apply : ∀ (u : U) (f : S → X), pU' (u, f) = pU u * ∏ s : S, pX u s (f s) := by
    intro u f
    rw [PMF.bind_apply, tsum_fintype_uncond, Finset.sum_eq_single u]
    · rw [PMF.map_apply, tsum_fintype_uncond, Finset.sum_eq_single f]
      · simp [PMF.pi_apply]
      · intro f' _ hf'
        split_ifs with h
        · cases h; exact (hf' rfl).elim
        · rfl
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro u' _ hu'
      rw [PMF.map_apply, tsum_fintype_uncond, Finset.sum_eq_zero, mul_zero]
      intro f' _
      split_ifs with h
      · cases h; exact (hu' rfl).elim
      · rfl
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hdet : IsDetCausalEncoder pX' := by
    rw [isDetCausalEncoder_iff]
    exact fun u' s ↦ ⟨u'.2 s, rfl⟩
  have hmap_joint : (causalStateJointPMF pS pU' pX' pY).map
      (fun z ↦ (z.1, z.2.1.1, z.2.2.1, z.2.2.2)) = causalStateJointPMF pS pU pX pY := by
    ext ⟨s, u, x, y⟩
    rw [PMF.map_apply, causalStateJointPMF_apply, tsum_fintype_uncond]
    trans (∑ f : S → X, if f s = x then
        pS s * (pU u * ∏ s' : S, pX u s' (f s')) * 1 * pY x s y else 0)
    · let e : (S × U' × X × Y) ≃ (S × U × X × Y) × (S → X) :=
        { toFun := fun z ↦ ((z.1, z.2.1.1, z.2.2.1, z.2.2.2), z.2.1.2)
          invFun := fun w ↦ (w.1.1, (w.1.2.1, w.2), w.1.2.2.1, w.1.2.2.2)
          left_inv := fun ⟨_, ⟨_, _⟩, _, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _, _, _⟩, _⟩ ↦ rfl }
      rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single (s, u, x, y)]
      · refine Finset.sum_congr rfl fun f _ ↦ ?_
        simp only [e, Equiv.coe_fn_symm_mk, ↓reduceIte, causalStateJointPMF_apply, hpU'_apply]
        by_cases hfs : f s = x
        · simp [pX', hfs]
        · simp [pX', hfs, Ne.symm hfs]
      · intro z _ hz
        refine Finset.sum_eq_zero fun f _ ↦ ?_
        split_ifs with h
        · exact False.elim (hz h.symm)
        · rfl
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hprod_split : ∀ f : S → X, (∏ s' : S, pX u s' (f s')) =
        pX u s (f s) * ∏ s' : {s' : S // s' ≠ s}, pX u s'.val (f s'.val) := by
      intro f
      rw [← Finset.mul_prod_erase Finset.univ (fun s' ↦ pX u s' (f s')) (Finset.mem_univ s)]
      congr 1
      exact Finset.prod_subtype (Finset.univ.erase s) (by simp) (fun s' ↦ pX u s' (f s'))
    let eqv := (Equiv.piSplitAt s (fun _ : S ↦ X)).symm
    rw [← eqv.sum_comp, Fintype.sum_prod_type]
    have hsplit_term : ∀ (x' : X) (g : {s' : S // s' ≠ s} → X),
        (if eqv (x', g) s = x then
          pS s * (pU u * ∏ s' : S, pX u s' (eqv (x', g) s')) * 1 * pY x s y else 0) =
        (if x' = x then (pS s * pU u * pX u s x * pY x s y) *
          ∏ s' : {s' : S // s' ≠ s}, pX u s'.val (g s') else 0) := by
      intro x' g
      have hs0 : eqv (x', g) s = x' := by simp [eqv]
      rw [hs0]
      split_ifs with hx'
      · subst hx'
        have hpr : (∏ s' : S, pX u s' (eqv (x', g) s')) =
            pX u s x' * ∏ s' : {s' : S // s' ≠ s}, pX u s'.val (g s') := by
          rw [hprod_split, hs0]
          congr 1
          refine Finset.prod_congr rfl fun s' _ ↦ ?_
          simp [eqv, s'.property]
        rw [hpr]
        ring
      · rfl
    simp_rw [hsplit_term]
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte, ← Finset.mul_sum]
      have hsum_rest : (∑ g : {s' : S // s' ≠ s} → X,
          ∏ s' : {s' : S // s' ≠ s}, pX u s'.val (g s')) = 1 := by
        rw [← Fintype.prod_sum (fun (s' : {s' : S // s' ≠ s}) (x' : X) ↦ pX u s'.val x')]
        exact Finset.prod_eq_one fun s' _ ↦ by rw [← tsum_fintype_uncond, (pX u s'.val).tsum_coe]
      rw [hsum_rest, mul_one]
    · intro x' _ hx'
      exact Finset.sum_eq_zero fun g _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx'
    · intro hmem; exact False.elim (hmem (Finset.mem_univ x))
  refine ⟨U', inferInstance, pU', pX', hdet, ?_, ?_⟩
  · let _ : MeasurableSpace S := ⊤
    let _ : MeasurableSpace U := ⊤
    let _ : MeasurableSpace U' := ⊤
    let _ : MeasurableSpace X := ⊤
    let _ : MeasurableSpace Y := ⊤
    have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
    have _ : MeasurableSingletonClass U := ⟨fun _ ↦ trivial⟩
    have _ : MeasurableSingletonClass U' := ⟨fun _ ↦ trivial⟩
    have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
    have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let P := causalStateJointPMF pS pU pX pY
    let P' := causalStateJointPMF pS pU' pX' pY
    have hmapUY : (P'.map fun z ↦ (z.2.1, z.2.2.2)).map (Prod.map Prod.fst id) =
        P.map fun z ↦ (z.2.1, z.2.2.2) := by
      dsimp only [P, P']
      rw [PMF.map_comp, ← hmap_joint, PMF.map_comp]
      rfl
    have hdpi : mutualInfo ((P'.map fun z ↦ (z.2.1,
      z.2.2.2)).toMeasure.map (Prod.map Prod.fst id)) ≤
        mutualInfo (P'.map fun z ↦ (z.2.1, z.2.2.2)).toMeasure :=
      mutualInfo_map_prodMap_le _ measurable_from_top measurable_from_top
    rw [PMF.toMeasure_map (Prod.map Prod.fst id) _
      (measurable_from_top.prodMap measurable_from_top), hmapUY] at hdpi
    have hle : (mutualInfo (P.map fun z ↦ (z.2.1, z.2.2.2)).toMeasure).toReal / Real.log 2 ≤
        (mutualInfo (P'.map fun z ↦ (z.2.1, z.2.2.2)).toMeasure).toReal / Real.log 2 := by
      refine div_le_div_of_nonneg_right ?_ hlog2.le
      exact ENNReal.toReal_mono (mutualInfo_ne_top_of_fintype _) hdpi
    have h1 : causalMessageMutualInfoBits pS pU pX pY =
        (mutualInfo (P.map fun z ↦ (z.2.1, z.2.2.2)).toMeasure).toReal / Real.log 2 := by
      rw [causalMessageMutualInfoBits_def, condMutualInfoRVBits_of_subsingleton_cond,
        entropyRVBits_eq_shannonEntropyRVReal P _ Measurable.of_discrete,
        entropyRVBits_eq_shannonEntropyRVReal P _ Measurable.of_discrete,
        entropyRVBits_eq_shannonEntropyRVReal P _ Measurable.of_discrete,
        toReal_mutualInfo_eq,
        show ((P.map fun z ↦ (z.2.1, z.2.2.2)).toMeasure).fst =
          (P.map fun z ↦ z.2.1).toMeasure from by
          rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, PMF.map_comp]; rfl,
        show ((P.map fun z ↦ (z.2.1, z.2.2.2)).toMeasure).snd =
          (P.map fun z ↦ z.2.2.2).toMeasure from by
          rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, PMF.map_comp]; rfl,
        shannonEntropyRVReal_def, shannonEntropyRVReal_def, shannonEntropyRVReal_def,
        PMF.toMeasure_map _ _ Measurable.of_discrete,
        PMF.toMeasure_map _ _ Measurable.of_discrete,
        PMF.toMeasure_map _ _ Measurable.of_discrete,
        shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure]
      ring
    have h2 : causalMessageMutualInfoBits pS pU' pX' pY =
        (mutualInfo (P'.map fun z ↦ (z.2.1, z.2.2.2)).toMeasure).toReal / Real.log 2 := by
      rw [causalMessageMutualInfoBits_def, condMutualInfoRVBits_of_subsingleton_cond,
        entropyRVBits_eq_shannonEntropyRVReal P' _ Measurable.of_discrete,
        entropyRVBits_eq_shannonEntropyRVReal P' _ Measurable.of_discrete,
        entropyRVBits_eq_shannonEntropyRVReal P' _ Measurable.of_discrete,
        toReal_mutualInfo_eq,
        show ((P'.map fun z ↦ (z.2.1, z.2.2.2)).toMeasure).fst =
          (P'.map fun z ↦ z.2.1).toMeasure from by
          rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, PMF.map_comp]; rfl,
        show ((P'.map fun z ↦ (z.2.1, z.2.2.2)).toMeasure).snd =
          (P'.map fun z ↦ z.2.2.2).toMeasure from by
          rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, PMF.map_comp]; rfl,
        shannonEntropyRVReal_def, shannonEntropyRVReal_def, shannonEntropyRVReal_def,
        PMF.toMeasure_map _ _ Measurable.of_discrete,
        PMF.toMeasure_map _ _ Measurable.of_discrete,
        PMF.toMeasure_map _ _ Measurable.of_discrete,
        shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure]
      ring
    linarith
  · rw [causalJointInputStateMutualInfoBits_def, causalJointInputStateMutualInfoBits_def,
      ← hmap_joint]
    simp only [condMutualInfoRVBits_def, condEntropyRVBits_def, PMF.map_comp]
    rfl

end Purification

/-! ### 2. Binary Vector Embeddings and 2-Universal Linear Hashing -/

section LinearHash

/-- Injective binary encoding `S ↪ (Fin m → ZMod 2)` whenever `Fintype.card S ≤ 2 ^ m`. -/
def bitVecEmbed {S : Type*} [Fintype S] (m : ℕ) (hm : Fintype.card S ≤ 2 ^ m) :
    S ↪ (Fin m → ZMod 2) :=
  { toFun := fun s i ↦ if ((Fintype.equivFin S s).val.testBit i.val) then 1 else 0
    inj' := fun s₁ s₂ h ↦ by
      apply (Fintype.equivFin S).injective
      ext1
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < m
      · have hhi := congrFun h ⟨i, hi⟩
        dsimp only at hhi
        cases hb₁ : (Fintype.equivFin S s₁).val.testBit i <;>
          cases hb₂ : (Fintype.equivFin S s₂).val.testBit i <;>
          simp [hb₁, hb₂] at hhi ⊢
      · have hlt₁ : (Fintype.equivFin S s₁).val < 2 ^ m :=
          lt_of_lt_of_le (Fintype.equivFin S s₁).isLt hm
        have hlt₂ : (Fintype.equivFin S s₂).val < 2 ^ m :=
          lt_of_lt_of_le (Fintype.equivFin S s₂).isLt hm
        have hp₁ : (Fintype.equivFin S s₁).val < 2 ^ i :=
          lt_of_lt_of_le hlt₁ (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hi))
        have hp₂ : (Fintype.equivFin S s₂).val < 2 ^ i :=
          lt_of_lt_of_le hlt₂ (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hi))
        rw [Nat.testBit_lt_two_pow hp₁, Nat.testBit_lt_two_pow hp₂] }

/-- Block binary encoding `(Fin n → S) ↪ (Fin (n * m) → ZMod 2)` built coordinatewise from
`bitVecEmbed`. -/
def blockBitVecEmbed {S : Type*} [Fintype S] (n m : ℕ) (hm : Fintype.card S ≤ 2 ^ m) :
    (Fin n → S) ↪ (Fin (n * m) → ZMod 2) :=
  { toFun := fun s k ↦ bitVecEmbed m hm (s (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2
    inj' := fun s₁ s₂ h ↦ by
      ext t
      apply (bitVecEmbed m hm).injective
      ext j
      have hk := congrFun h (finProdFinEquiv (t, j))
      simpa using hk }

/-- Binary linear hash `A *ᵥ v` mapping `v : Fin d → ZMod 2` to `Fin r → ZMod 2` via
`A : Matrix (Fin r) (Fin d) (ZMod 2)`. -/
def linearHash {r d : ℕ} (A : Matrix (Fin r) (Fin d) (ZMod 2)) (v : Fin d → ZMod 2) :
    Fin r → ZMod 2 :=
  Matrix.mulVec A v

/-- Definitional unfolding of `linearHash`. -/
lemma linearHash_def {r d : ℕ} (A : Matrix (Fin r) (Fin d) (ZMod 2)) (v : Fin d → ZMod 2) :
    linearHash A v = Matrix.mulVec A v := by rfl

/-- Pointwise coordinate evaluation of `linearHash`. -/
@[simp, grind =] theorem linearHash_apply {r d : ℕ} (A : Matrix (Fin r) (Fin d) (ZMod 2))
    (v : Fin d → ZMod 2) (i : Fin r) :
    linearHash A v i = ∑ j : Fin d, A i j * v j := by
  simp [linearHash_def, Matrix.mulVec_apply, dotProduct]

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma linearHash_updateCol {r d : ℕ} (A : Matrix (Fin r) (Fin d) (ZMod 2))
    (j₀ : Fin d) (c : Fin r → ZMod 2) (w : Fin d → ZMod 2) :
    linearHash (A.updateCol j₀ c) w =
      fun i ↦ linearHash A w i + (c i - A i j₀) * w j₀ := by
  ext i
  rw [linearHash_apply, linearHash_apply,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ A.updateCol j₀ c i j * w j) (Finset.mem_univ j₀),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ A i j * w j) (Finset.mem_univ j₀)]
  have hrest : (∑ j ∈ Finset.univ.erase j₀, A.updateCol j₀ c i j * w j) =
      ∑ j ∈ Finset.univ.erase j₀, A i j * w j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hj)]
  rw [Matrix.updateCol_self, hrest]
  ring

/-- **2-universality of random binary matrices**: for any distinct `v₁ ≠ v₂` in `Fin d → ZMod 2`,
the fraction of matrices `A : Matrix (Fin r) (Fin d) (ZMod 2)` satisfying
`linearHash A v₁ = linearHash A v₂` is `(2 : ℝ) ^ (-(r : ℝ))`. -/
theorem linearHash_collision_prob (r d : ℕ) {v₁ v₂ : Fin d → ZMod 2} (hne : v₁ ≠ v₂) :
    (∑ A : Matrix (Fin r) (Fin d) (ZMod 2),
        if linearHash A v₁ = linearHash A v₂ then (1 : ℝ) else 0) /
      (Fintype.card (Matrix (Fin r) (Fin d) (ZMod 2)) : ℝ) = (2 : ℝ) ^ (-(r : ℝ)) := by
  classical
  have hdiff : v₁ - v₂ ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hdiff
  have hw1 : (v₁ - v₂) j₀ = 1 := by
    rcases zmod_two_eq_zero_or_one ((v₁ - v₂) j₀) with h0 | h1
    · exact False.elim (hj₀ h0)
    · exact h1
  have hlin : ∀ A : Matrix (Fin r) (Fin d) (ZMod 2),
      (linearHash A v₁ = linearHash A v₂) ↔ (linearHash A (v₁ - v₂) = 0) := fun A ↦ by
    rw [linearHash_def, linearHash_def]
    change A.mulVec v₁ = A.mulVec v₂ ↔ A.mulVec (v₁ - v₂) = 0
    rw [Matrix.mulVec_sub, sub_eq_zero]
  let w : Fin d → ZMod 2 := v₁ - v₂
  let flip : (Fin r → ZMod 2) → Matrix (Fin r) (Fin d) (ZMod 2) →
      Matrix (Fin r) (Fin d) (ZMod 2) :=
    fun c A ↦ A.updateCol j₀ (fun i ↦ A i j₀ + c i)
  have hflip_hash : ∀ (c : Fin r → ZMod 2) (A : Matrix (Fin r) (Fin d) (ZMod 2)),
      linearHash (flip c A) w = linearHash A w + c := fun c A ↦ by
    ext i
    dsimp only [flip, Pi.add_apply]
    rw [linearHash_updateCol]
    have hwj : w j₀ = 1 := hw1
    rw [hwj]
    ring
  have hflip_invol : ∀ (c : Fin r → ZMod 2) (A : Matrix (Fin r) (Fin d) (ZMod 2)),
      flip c (flip c A) = A := fun c A ↦ by
    ext i j
    by_cases hj : j = j₀
    · subst hj
      simp only [flip, Matrix.updateCol_self]
      rcases zmod_two_eq_zero_or_one (A i j) with hA | hA <;>
        rcases zmod_two_eq_zero_or_one (c i) with hc | hc <;>
        simp only [hA, hc] <;> decide
    · simp [flip, Matrix.updateCol_ne hj]
  have hbij_c : ∀ c : Fin r → ZMod 2,
      (∑ A : Matrix (Fin r) (Fin d) (ZMod 2),
        if linearHash A w = 0 then (1 : ℝ) else 0) =
      (∑ A : Matrix (Fin r) (Fin d) (ZMod 2),
        if linearHash A w = c then (1 : ℝ) else 0) := by
    intro c
    let eA : Matrix (Fin r) (Fin d) (ZMod 2) ≃ Matrix (Fin r) (Fin d) (ZMod 2) :=
      { toFun := flip c
        invFun := flip c
        left_inv := hflip_invol c
        right_inv := hflip_invol c }
    rw [← eA.sum_comp]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    have heq : (linearHash (flip c A) w = 0) ↔ (linearHash A w = c) := by
      rw [hflip_hash]
      constructor
      · intro h
        ext i
        have hi := congrFun h i
        simp only [Pi.add_apply, Pi.zero_apply] at hi
        rcases zmod_two_eq_zero_or_one (linearHash A w i) with hA | hA <;>
          rcases zmod_two_eq_zero_or_one (c i) with hc | hc <;>
          simp_all
      · intro h
        rw [h]
        ext i
        simp only [Pi.add_apply, Pi.zero_apply]
        rcases zmod_two_eq_zero_or_one (c i) with hc | hc <;> rw [hc] <;> decide
    simp [eA, heq]
  have hsum_all : (Fintype.card (Fin r → ZMod 2) : ℝ) *
      (∑ A : Matrix (Fin r) (Fin d) (ZMod 2),
        if linearHash A w = 0 then (1 : ℝ) else 0) =
      (Fintype.card (Matrix (Fin r) (Fin d) (ZMod 2)) : ℝ) := by
    calc (Fintype.card (Fin r → ZMod 2) : ℝ) *
          (∑ A : Matrix (Fin r) (Fin d) (ZMod 2),
            if linearHash A w = 0 then (1 : ℝ) else 0)
      _ = ∑ _c : Fin r → ZMod 2,
            ∑ A : Matrix (Fin r) (Fin d) (ZMod 2),
              if linearHash A w = 0 then (1 : ℝ) else 0 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ c : Fin r → ZMod 2,
            ∑ A : Matrix (Fin r) (Fin d) (ZMod 2),
              if linearHash A w = c then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun c _ ↦ hbij_c c
      _ = ∑ A : Matrix (Fin r) (Fin d) (ZMod 2),
            ∑ c : Fin r → ZMod 2,
              if linearHash A w = c then (1 : ℝ) else 0 := Finset.sum_comm
      _ = ∑ _A : Matrix (Fin r) (Fin d) (ZMod 2), (1 : ℝ) := by
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          rw [Finset.sum_ite_eq]
          simp
      _ = (Fintype.card (Matrix (Fin r) (Fin d) (ZMod 2)) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcard_r : (Fintype.card (Fin r → ZMod 2) : ℝ) = (2 : ℝ) ^ r := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_num
  have hcard_r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  simp_rw [hlin]
  rw [← hsum_all, hcard_r]
  change (∑ x : Matrix (Fin r) (Fin d) (ZMod 2), if linearHash x w = 0 then (1 : ℝ) else 0) /
      ((2 : ℝ) ^ r * ∑ A : Matrix (Fin r) (Fin d) (ZMod 2),
        if linearHash A w = 0 then (1 : ℝ) else 0) =
      (2 : ℝ) ^ (-(r : ℝ))
  have hpos_sum : 0 < ∑ A : Matrix (Fin r) (Fin d) (ZMod 2),
      if linearHash A w = 0 then (1 : ℝ) else 0 := by
    have hprod_pos : (0 : ℝ) < (2 : ℝ) ^ r *
        ∑ A : Matrix (Fin r) (Fin d) (ZMod 2), if linearHash A w = 0 then (1 : ℝ) else 0 := by
      rw [← hcard_r, hsum_all]
      exact Nat.cast_pos.mpr Fintype.card_pos
    exact pos_of_mul_pos_right hprod_pos hcard_r_pos.le
  rw [div_mul_cancel_right₀ hpos_sum.ne', ← Real.rpow_natCast (2 : ℝ) r,
    ← Real.rpow_neg (by norm_num)]

end LinearHash

/-! ### 3. Slepian–Wolf Typical Binning Error Bound -/

section SlepianWolf

/-- **Slepian–Wolf linear binning error bound**: given a joint distribution `P : PMF (S × Z)`,
an injective binary embedding `emb : S ↪ (Fin d → ZMod 2)`, and an event `E : Set (S × Z)` whose
every `z`-fiber `{s | (s, z) ∈ E}` has cardinality at most `K`, there exists a parity-check matrix
`A : Matrix (Fin r) (Fin d) (ZMod 2)` and decoder `dec : Z × (Fin r → ZMod 2) → S` with
`P[dec(Z, A *ᵥ emb S) ≠ S] ≤ P(Eᶜ) + K · 2^(-r)`. -/
theorem exists_linearHash_slepianWolf_error_le {S Z : Type*} [Finite S] [Finite Z]
    {d : ℕ} (P : PMF (S × Z)) (emb : S ↪ (Fin d → ZMod 2)) (E : Set (S × Z)) (K : ℕ)
    (hK : ∀ z : Z, {s : S | (s, z) ∈ E}.ncard ≤ K) (r : ℕ) :
    ∃ (A : Matrix (Fin r) (Fin d) (ZMod 2)) (dec : Z × (Fin r → ZMod 2) → S),
      (P.toOuterMeasure {p : S × Z | dec (p.2, linearHash A (emb p.1)) ≠ p.1}).toReal ≤
        (P.toOuterMeasure Eᶜ).toReal + (K : ℝ) * (2 : ℝ) ^ (-(r : ℝ)) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype Z := Fintype.ofFinite Z
  obtain ⟨⟨s₀, _⟩, _⟩ := P.support_nonempty
  let decA : Matrix (Fin r) (Fin d) (ZMod 2) → Z × (Fin r → ZMod 2) → S := fun A zw ↦
    if h : ∃ s : S, (s, zw.1) ∈ E ∧ linearHash A (emb s) = zw.2 then
      Classical.choose h
    else s₀
  have herr_sub : ∀ A : Matrix (Fin r) (Fin d) (ZMod 2),
      {p : S × Z | decA A (p.2, linearHash A (emb p.1)) ≠ p.1} ⊆
        Eᶜ ∪ {p : S × Z | ∃ s' : S, s' ≠ p.1 ∧ (s', p.2) ∈ E ∧
          linearHash A (emb s') = linearHash A (emb p.1)} := by
    intro A ⟨s, z⟩ hne
    by_cases hE : (s, z) ∈ E
    · right
      dsimp only [Set.mem_ofPred_eq, decA] at hne ⊢
      have hex : ∃ s' : S, (s', z) ∈ E ∧ linearHash A (emb s') = linearHash A (emb s) :=
        ⟨s, hE, rfl⟩
      rw [dite_eq_left hex] at hne
      exact ⟨Classical.choose hex, hne, (Classical.choose_spec hex).1,
        (Classical.choose_spec hex).2⟩
    · left
      exact hE
  let collInd : Matrix (Fin r) (Fin d) (ZMod 2) → S → Z → ℝ := fun A s z ↦
    if ∃ s' : S, s' ≠ s ∧ (s', z) ∈ E ∧ linearHash A (emb s') = linearHash A (emb s) then 1 else 0
  have herr_bound : ∀ A : Matrix (Fin r) (Fin d) (ZMod 2),
      (P.toOuterMeasure {p : S × Z | decA A (p.2, linearHash A (emb p.1)) ≠ p.1}).toReal ≤
        (P.toOuterMeasure Eᶜ).toReal +
          ∑ p : S × Z, (P p).toReal * collInd A p.1 p.2 := by
    intro A
    have h1 : (P.toOuterMeasure {p : S × Z | decA A (p.2, linearHash A (emb p.1)) ≠ p.1}).toReal ≤
        (P.toOuterMeasure (Eᶜ ∪ {p : S × Z | ∃ s' : S, s' ≠ p.1 ∧ (s', p.2) ∈ E ∧
          linearHash A (emb s') = linearHash A (emb p.1)})).toReal :=
      ENNReal.toReal_mono (P.toOuterMeasure_apply_ne_top _) (P.toOuterMeasure.mono (herr_sub A))
    have h2 : (P.toOuterMeasure (Eᶜ ∪ {p : S × Z | ∃ s' : S, s' ≠ p.1 ∧ (s', p.2) ∈ E ∧
          linearHash A (emb s') = linearHash A (emb p.1)})).toReal ≤
        (P.toOuterMeasure Eᶜ).toReal +
          (P.toOuterMeasure {p : S × Z | ∃ s' : S, s' ≠ p.1 ∧ (s', p.2) ∈ E ∧
            linearHash A (emb s') = linearHash A (emb p.1)}).toReal := by
      rw [← ENNReal.toReal_add (P.toOuterMeasure_apply_ne_top _) (P.toOuterMeasure_apply_ne_top _)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
        ⟨P.toOuterMeasure_apply_ne_top _, P.toOuterMeasure_apply_ne_top _⟩)
        (measure_union_le _ _)
    have h3 : (P.toOuterMeasure {p : S × Z | ∃ s' : S, s' ≠ p.1 ∧ (s', p.2) ∈ E ∧
          linearHash A (emb s') = linearHash A (emb p.1)}).toReal =
        ∑ p : S × Z, (P p).toReal * collInd A p.1 p.2 := by
      rw [PMF.toReal_toOuterMeasure_apply_fintype]
      refine Finset.sum_congr rfl fun ⟨s, z⟩ _ ↦ ?_
      dsimp only [collInd]
      split_ifs with h <;> simp [h]
    linarith
  have hcoll_pt : ∀ (s : S) (z : Z),
      (∑ A : Matrix (Fin r) (Fin d) (ZMod 2), collInd A s z) /
        (Fintype.card (Matrix (Fin r) (Fin d) (ZMod 2)) : ℝ) ≤
        (K : ℝ) * (2 : ℝ) ^ (-(r : ℝ)) := by
    intro s z
    let Fz : Finset S := (Finset.univ.filter fun s' : S ↦ (s', z) ∈ E).erase s
    have hFz_card : (Fz.card : ℝ) ≤ K := by
      have hcard : (Finset.univ.filter fun s' : S ↦ (s', z) ∈ E).card ≤ K := by
        have hcoe : ((Finset.univ.filter fun s' : S ↦ (s', z) ∈ E : Finset S) : Set S) =
            {s' : S | (s', z) ∈ E} := by ext s'; simp
        rw [← Set.ncard_coe_finset, hcoe]
        exact hK z
      exact_mod_cast (Finset.card_erase_le.trans hcard)
    have hle_sum : ∀ A : Matrix (Fin r) (Fin d) (ZMod 2),
        collInd A s z ≤ ∑ s' ∈ Fz,
          if linearHash A (emb s') = linearHash A (emb s) then (1 : ℝ) else 0 := by
      intro A
      dsimp only [collInd]
      split_ifs with hex
      · rcases hex with ⟨s', hs'_ne, hs'_E, hs'_hash⟩
        have hs'_mem : s' ∈ Fz :=
          Finset.mem_erase.mpr ⟨hs'_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ s', hs'_E⟩⟩
        have h1 : (1 : ℝ) = if linearHash A (emb s') = linearHash A (emb s) then 1 else 0 := by
          simp [hs'_hash]
        have hle_single : (if linearHash A (emb s') = linearHash A (emb s) then (1 : ℝ) else 0) ≤
            ∑ s'' ∈ Fz, if linearHash A (emb s'') = linearHash A (emb s) then (1 : ℝ) else 0 :=
          Finset.single_le_sum
            (f := fun s'' ↦ if linearHash A (emb s'') = linearHash A (emb s) then (1 : ℝ) else 0)
            (fun _ _ ↦ by positivity) hs'_mem
        calc (1 : ℝ) = if linearHash A (emb s') = linearHash A (emb s) then 1 else 0 := h1
          _ ≤ ∑ s'' ∈ Fz, if linearHash A (emb s'') = linearHash A (emb s) then (1 : ℝ) else 0 :=
              hle_single
      · positivity
    have hcard_pos : (0 : ℝ) < Fintype.card (Matrix (Fin r) (Fin d) (ZMod 2)) :=
      Nat.cast_pos.mpr Fintype.card_pos
    calc (∑ A : Matrix (Fin r) (Fin d) (ZMod 2), collInd A s z) /
          (Fintype.card (Matrix (Fin r) (Fin d) (ZMod 2)) : ℝ)
      _ ≤ (∑ A : Matrix (Fin r) (Fin d) (ZMod 2), ∑ s' ∈ Fz,
            if linearHash A (emb s') = linearHash A (emb s) then (1 : ℝ) else 0) /
          (Fintype.card (Matrix (Fin r) (Fin d) (ZMod 2)) : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun A _ ↦ hle_sum A) hcard_pos.le
      _ = ∑ s' ∈ Fz,
            (∑ A : Matrix (Fin r) (Fin d) (ZMod 2),
              if linearHash A (emb s') = linearHash A (emb s) then (1 : ℝ) else 0) /
            (Fintype.card (Matrix (Fin r) (Fin d) (ZMod 2)) : ℝ) := by
          rw [Finset.sum_comm, Finset.sum_div]
      _ = ∑ _s' ∈ Fz, (2 : ℝ) ^ (-(r : ℝ)) := by
          refine Finset.sum_congr rfl fun s' hs' ↦ ?_
          have hne_emb : emb s' ≠ emb s :=
            fun heq ↦ (Finset.mem_erase.mp hs').1 (emb.injective heq)
          exact linearHash_collision_prob r d hne_emb
      _ = (Fz.card : ℝ) * (2 : ℝ) ^ (-(r : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * (2 : ℝ) ^ (-(r : ℝ)) :=
          mul_le_mul_of_nonneg_right hFz_card (by positivity)
  have hcard_pos : (0 : ℝ) < Fintype.card (Matrix (Fin r) (Fin d) (ZMod 2)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have havg_le : (∑ A : Matrix (Fin r) (Fin d) (ZMod 2),
        ∑ p : S × Z, (P p).toReal * collInd A p.1 p.2) ≤
      ∑ _A : Matrix (Fin r) (Fin d) (ZMod 2), (K : ℝ) * (2 : ℝ) ^ (-(r : ℝ)) := by
    rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpt : ∀ p : S × Z,
        (∑ A : Matrix (Fin r) (Fin d) (ZMod 2), (P p).toReal * collInd A p.1 p.2) ≤
          (P p).toReal * ((Fintype.card (Matrix (Fin r) (Fin d) (ZMod 2)) : ℝ) *
            ((K : ℝ) * (2 : ℝ) ^ (-(r : ℝ)))) := fun p ↦ by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hdiv := (div_le_iff₀ hcard_pos).mp (hcoll_pt p.1 p.2)
      linarith
    calc ∑ p : S × Z, ∑ A : Matrix (Fin r) (Fin d) (ZMod 2), (P p).toReal * collInd A p.1 p.2
      _ ≤ ∑ p : S × Z, (P p).toReal *
            ((Fintype.card (Matrix (Fin r) (Fin d) (ZMod 2)) : ℝ) *
              ((K : ℝ) * (2 : ℝ) ^ (-(r : ℝ)))) := Finset.sum_le_sum fun p _ ↦ hpt p
      _ = (∑ p : S × Z, (P p).toReal) *
            ((Fintype.card (Matrix (Fin r) (Fin d) (ZMod 2)) : ℝ) *
              ((K : ℝ) * (2 : ℝ) ^ (-(r : ℝ)))) := (Finset.sum_mul _ _ _).symm
      _ = (Fintype.card (Matrix (Fin r) (Fin d) (ZMod 2)) : ℝ) *
            ((K : ℝ) * (2 : ℝ) ^ (-(r : ℝ))) := by
          rw [P.sum_toReal_eq_one, one_mul]
  obtain ⟨A, _, hA⟩ := Finset.exists_le_of_sum_le
    (Finset.univ_nonempty (α := Matrix (Fin r) (Fin d) (ZMod 2))) havg_le
  exact ⟨A, decA A, (herr_bound A).trans (add_le_add le_rfl hA)⟩

end SlepianWolf

/-! ### 4. Base-2 Rényi-2 Entropy Bound and Leftover Hashing -/

section LeftoverHashing

/-- **Rényi-2 lower bound on Shannon entropy**: for any finite `PMF α`,
`-\log_2 \sum_a q(a)^2 ≤ H_2(q)`. -/
theorem pmfRenyiTwo_le_entropyBits {α : Type*} [Fintype α] (q : PMF α) :
    -Real.logb 2 (∑ a : α, (q a).toReal ^ 2) ≤ entropyRVBits q id := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let s : Finset α := Finset.univ.filter fun a : α ↦ 0 < (q a).toReal
  have hsum_w : ∑ a ∈ s, (q a).toReal = 1 := by
    have hcompl : ∑ a ∈ Finset.univ, (q a).toReal = ∑ a ∈ s, (q a).toReal := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : α ↦ 0 < (q a).toReal)]
      have hzero : ∑ a ∈ Finset.univ.filter (fun a : α ↦ ¬ 0 < (q a).toReal), (q a).toReal = 0 :=
        Finset.sum_eq_zero fun a ha ↦
          le_antisymm (not_lt.mp (Finset.mem_filter.mp ha).2) ENNReal.toReal_nonneg
      rw [hzero, add_zero]
    rw [← hcompl, q.sum_toReal_eq_one]
  have hjen : ∑ a ∈ s, (q a).toReal • Real.log (q a).toReal ≤
      Real.log (∑ a ∈ s, (q a).toReal • (q a).toReal) :=
    strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (fun _ _ ↦ ENNReal.toReal_nonneg) hsum_w (fun a ha ↦ (Finset.mem_filter.mp ha).2)
  have hsum_sq : (∑ a ∈ s, (q a).toReal • (q a).toReal) = ∑ a : α, (q a).toReal ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : α ↦ 0 < (q a).toReal)]
    have hzero : ∑ a ∈ Finset.univ.filter (fun a : α ↦ ¬ 0 < (q a).toReal), (q a).toReal ^ 2 = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        have hq0 : (q a).toReal = 0 :=
          le_antisymm (not_lt.mp (Finset.mem_filter.mp ha).2) ENNReal.toReal_nonneg
        simp [hq0]
    rw [hzero, add_zero]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [smul_eq_mul, sq]
  have hent_eq : -∑ a ∈ s, (q a).toReal • Real.log (q a).toReal = pmfShannonEntropyReal q := by
    rw [pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : α ↦ 0 < (q a).toReal)]
    have hzero : ∑ a ∈ Finset.univ.filter (fun a : α ↦ ¬ 0 < (q a).toReal),
        Real.negMulLog (q a).toReal = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        have hq0 : (q a).toReal = 0 :=
          le_antisymm (not_lt.mp (Finset.mem_filter.mp ha).2) ENNReal.toReal_nonneg
        simp [hq0]
    rw [hzero, add_zero]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [smul_eq_mul, Real.negMulLog]; ring
  rw [hsum_sq] at hjen
  rw [entropyRVBits_def, PMF.map_id, Real.logb, ← neg_div, div_le_div_iff_of_pos_right hlog2,
    ← hent_eq]
  linarith

private lemma condEntropyRVBits_eq_sum_fiber {S Z : Type*} [Fintype S] [Fintype Z]
    (Q : PMF (S × Z)) :
    condEntropyRVBits Q Prod.fst Prod.snd =
      ∑ z : Z, if hz : Q.map Prod.snd z ≠ 0 then
        (Q.map Prod.snd z).toReal * entropyRVBits (Q.fiberCond Prod.snd z hz) Prod.fst
      else 0 := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmap_id : (Q.map fun ω : S × Z ↦ (ω.1, ω.2)) = Q := by
    ext ⟨s, z⟩
    rw [PMF.map_apply, tsum_fintype_uncond, Finset.sum_eq_single (s, z)]
    · simp
    · intro p _ hp
      split_ifs with h
      · exact False.elim (hp h.symm)
      · rfl
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [condEntropyRVBits_def, hmap_id, pmfCondEntropyReal_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : Q.map Prod.snd z = 0
  · simp only [hz]
    have hsum0 : (∑ a : S, (Q (a, z)).toReal *
        Real.log (ENNReal.toReal 0 / (Q (a, z)).toReal)) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hq0 : Q (s, z) = 0 := by
        by_contra hne
        have hm : Q.map Prod.snd z ≠ 0 := by
          rw [PMF.map_apply, tsum_fintype_uncond]
          have hle : Q (s, z) ≤ ∑ p : S × Z, if z = p.2 then Q p else 0 := by
            calc Q (s, z) = if z = (s, z).2 then Q (s, z) else 0 := by simp
              _ ≤ ∑ p : S × Z, if z = p.2 then Q p else 0 :=
                  Finset.single_le_sum (f := fun p : S × Z ↦ if z = p.2 then Q p else 0)
                    (fun _ _ ↦ zero_le) (Finset.mem_univ (s, z))
          exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hne) hle)
        exact hm hz
      rw [hq0, ENNReal.toReal_zero, zero_mul]
    rw [hsum0, zero_div]
    simp
  · rw [dite_eq_left hz]
    have hmap_fst_fiber : (Q.fiberCond Prod.snd z hz).map Prod.fst =
        PMF.ofFintype (fun s : S ↦ Q (s, z) * (Q.map Prod.snd z)⁻¹) (by
          rw [← Finset.sum_mul, ← pmf_map_snd_apply_sum Q z,
            ENNReal.mul_inv_cancel hz (PMF.apply_ne_top _ _)]) := by
      ext s
      rw [PMF.map_apply, tsum_fintype_uncond, Fintype.sum_prod_type]
      simp only [PMF.ofFintype_apply, PMF.fiberCond_apply, Set.indicator, Set.mem_preimage,
        Set.mem_singleton_iff]
      rw [Finset.sum_eq_single s]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single z]
        · simp
        · intro z' _ hz'
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz', zero_mul]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ z))
      · intro s' _ hs'
        exact Finset.sum_eq_zero fun z' _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hs'
      · intro hmem; exact False.elim (hmem (Finset.mem_univ s))
    have hz_pos : 0 < (Q.map Prod.snd z).toReal :=
      ENNReal.toReal_pos hz (PMF.apply_ne_top _ _)
    rw [entropyRVBits_def, hmap_fst_fiber, pmfShannonEntropyReal_def]
    simp only [PMF.ofFintype_apply]
    have hterm : ∀ s : S,
        (Q (s, z)).toReal * Real.log ((Q.map Prod.snd z).toReal / (Q (s, z)).toReal) =
        (Q.map Prod.snd z).toReal * Real.negMulLog (Q (s, z) * (Q.map Prod.snd z)⁻¹).toReal := by
      intro s
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv]
      by_cases hq0 : (Q (s, z)).toReal = 0
      · simp [hq0]
      · have hq_pos : 0 < (Q (s, z)).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq0)
        rw [Real.negMulLog, Real.log_mul hq_pos.ne' (inv_pos.mpr hz_pos).ne',
          Real.log_div hz_pos.ne' hq_pos.ne', Real.log_inv]
        field_simp [hz_pos.ne']
        ring
    simp_rw [hterm, ← Finset.mul_sum]
    ring

private lemma linearHash_coll_avg_le {S : Type*} [Fintype S] {r d : ℕ}
    (emb : S ↪ (Fin d → ZMod 2)) (pCond : S → ℝ)
    (hp_nn : ∀ s, 0 ≤ pCond s) (hp_sum : ∑ s : S, pCond s = 1)
    {M : ℝ} (hp_le : ∀ s, pCond s ≤ M) :
    (∑ A : Matrix (Fin r) (Fin d) (ZMod 2),
      ∑ y : Fin r → ZMod 2,
        (∑ s : S, if linearHash A (emb s) = y then pCond s else 0) ^ 2) /
      (Fintype.card (Matrix (Fin r) (Fin d) (ZMod 2)) : ℝ) ≤
      (2 : ℝ) ^ (-(r : ℝ)) + M := by
  classical
  have hsq_A : ∀ A : Matrix (Fin r) (Fin d) (ZMod 2),
      (∑ y : Fin r → ZMod 2,
        (∑ s : S, if linearHash A (emb s) = y then pCond s else 0) ^ 2) =
        ∑ s₁ : S, ∑ s₂ : S,
          if linearHash A (emb s₁) = linearHash A (emb s₂) then pCond s₁ * pCond s₂ else 0 := by
    intro A
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    trans (∑ y : Fin r → ZMod 2,
        if y = linearHash A (emb s₁) ∧ y = linearHash A (emb s₂) then
          pCond s₁ * pCond s₂ else 0)
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases h1 : linearHash A (emb s₁) = y <;> by_cases h2 : linearHash A (emb s₂) = y
      · simp [h1, h2]
      · have h2' : y ≠ linearHash A (emb s₂) := Ne.symm h2
        simp [h1, h2, h2']
      · have h1' : y ≠ linearHash A (emb s₁) := Ne.symm h1
        simp [h1, h2, h1']
      · have h1' : y ≠ linearHash A (emb s₁) := Ne.symm h1
        simp [h1, h2, h1']
    · by_cases h12 : linearHash A (emb s₁) = linearHash A (emb s₂)
      · simp only [h12, ↓reduceIte, and_self]
        rw [Finset.sum_eq_single (linearHash A (emb s₂))]
        · simp
        · intro y _ hy; simp [hy]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · simp only [h12, ↓reduceIte]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        split_ifs with hy
        · exact False.elim (h12 (hy.1.symm.trans hy.2))
        · rfl
  let N : ℝ := Fintype.card (Matrix (Fin r) (Fin d) (ZMod 2))
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  simp_rw [hsq_A]
  rw [Finset.sum_comm]
  have hswap2 : ∀ s₁ : S,
      (∑ A : Matrix (Fin r) (Fin d) (ZMod 2), ∑ s₂ : S,
        if linearHash A (emb s₁) = linearHash A (emb s₂) then pCond s₁ * pCond s₂ else 0) =
      ∑ s₂ : S, ∑ A : Matrix (Fin r) (Fin d) (ZMod 2),
        if linearHash A (emb s₁) = linearHash A (emb s₂) then pCond s₁ * pCond s₂ else 0 :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hswap2]
  rw [Finset.sum_div]
  have hdiv2 : (∑ s₁ : S, (∑ s₂ : S, ∑ A : Matrix (Fin r) (Fin d) (ZMod 2),
        if linearHash A (emb s₁) = linearHash A (emb s₂) then pCond s₁ * pCond s₂ else 0) / N) =
      ∑ s₁ : S, ∑ s₂ : S, (∑ A : Matrix (Fin r) (Fin d) (ZMod 2),
        if linearHash A (emb s₁) = linearHash A (emb s₂) then pCond s₁ * pCond s₂ else 0) / N :=
    Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_div _ _ _
  rw [hdiv2]
  have hsplit_s1 : ∀ s₁ : S,
      (∑ s₂ : S, (∑ A : Matrix (Fin r) (Fin d) (ZMod 2),
          if linearHash A (emb s₁) = linearHash A (emb s₂) then pCond s₁ * pCond s₂ else 0) / N) =
        pCond s₁ * pCond s₁ +
        ∑ s₂ ∈ Finset.univ.erase s₁, pCond s₁ * pCond s₂ * (2 : ℝ) ^ (-(r : ℝ)) := by
    intro s₁
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₁)]
    congr 1
    · have hid : (∑ A : Matrix (Fin r) (Fin d) (ZMod 2),
          if linearHash A (emb s₁) = linearHash A (emb s₁) then pCond s₁ * pCond s₁ else 0) =
          N * (pCond s₁ * pCond s₁) := by
        trans ∑ _A : Matrix (Fin r) (Fin d) (ZMod 2), pCond s₁ * pCond s₁
        · exact Finset.sum_congr rfl fun A _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd rfl h
        · simp [N]
      rw [hid, mul_div_cancel_left₀ _ hN_pos.ne']
    · refine Finset.sum_congr rfl fun s₂ hs₂ ↦ ?_
      have hne : emb s₁ ≠ emb s₂ := fun h ↦ (Finset.mem_erase.mp hs₂).1 (emb.injective h).symm
      have hmul : (∑ A : Matrix (Fin r) (Fin d) (ZMod 2),
            if linearHash A (emb s₁) = linearHash A (emb s₂) then pCond s₁ * pCond s₂ else 0) =
          (pCond s₁ * pCond s₂) *
            ∑ A : Matrix (Fin r) (Fin d) (ZMod 2),
              if linearHash A (emb s₁) = linearHash A (emb s₂) then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        split_ifs <;> ring
      rw [hmul, mul_div_assoc, linearHash_collision_prob r d hne]
  simp_rw [hsplit_s1, Finset.sum_add_distrib]
  have hdiag : ∑ s₁ : S, pCond s₁ * pCond s₁ ≤ M := by
    calc ∑ s₁ : S, pCond s₁ * pCond s₁
      _ ≤ ∑ s₁ : S, pCond s₁ * M :=
          Finset.sum_le_sum fun s₁ _ ↦ mul_le_mul_of_nonneg_left (hp_le s₁) (hp_nn s₁)
      _ = (∑ s₁ : S, pCond s₁) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [hp_sum, one_mul]
  have hoff : (∑ s₁ : S, ∑ s₂ ∈ Finset.univ.erase s₁,
        pCond s₁ * pCond s₂ * (2 : ℝ) ^ (-(r : ℝ))) ≤ (2 : ℝ) ^ (-(r : ℝ)) := by
    calc ∑ s₁ : S, ∑ s₂ ∈ Finset.univ.erase s₁,
          pCond s₁ * pCond s₂ * (2 : ℝ) ^ (-(r : ℝ))
      _ ≤ ∑ s₁ : S, ∑ s₂ : S, pCond s₁ * pCond s₂ * (2 : ℝ) ^ (-(r : ℝ)) := by
          refine Finset.sum_le_sum fun s₁ _ ↦ Finset.sum_le_univ_sum_of_nonneg fun s₂ ↦ ?_
          exact mul_nonneg (mul_nonneg (hp_nn s₁) (hp_nn s₂)) (by positivity)
      _ = (∑ s₁ : S, pCond s₁) * (∑ s₂ : S, pCond s₂) * (2 : ℝ) ^ (-(r : ℝ)) := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = (2 : ℝ) ^ (-(r : ℝ)) := by rw [hp_sum, one_mul, one_mul]
  linarith

/-- **Leftover conditional entropy bound under 2-universal linear hashing**: given
`P : PMF (S × Z)`, an embedding `emb : S ↪ (Fin d → ZMod 2)`, an event `E : Set (S × Z)` where
every `(s, z) ∈ E` satisfies `P(s, z) ≤ L · P_Z(z)` (`0 < L`), and a threshold `δ ∈ (0, 1)`, there
exists a matrix `A : Matrix (Fin r) (Fin d) (ZMod 2)` such that
`H_2(A *ᵥ emb S | Z) ≥ max 0 (1 - P(Eᶜ)/δ - P(Eᶜ)) · (-log_2(2^(-r) + L / (1 - δ)))`.
Taking `max 0` around the good-mass factor keeps the inequality valid unconditionally even if both
`1 - P(Eᶜ)/δ - P(Eᶜ) < 0` and `2^(-r) + L / (1 - δ) > 1`. -/
theorem exists_linearHash_condEntropy_ge {S Z : Type*} [Finite S] [Fintype Z]
    {d : ℕ} (P : PMF (S × Z)) (emb : S ↪ (Fin d → ZMod 2)) (E : Set (S × Z))
    {L : ℝ} (hL : 0 < L)
    (hbound : ∀ p ∈ E, (P p).toReal ≤ L * (P.map Prod.snd p.2).toReal)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hE_nonempty : E.Nonempty ∧ ∃ p ∈ E, P p ≠ 0) (r : ℕ) :
    ∃ A : Matrix (Fin r) (Fin d) (ZMod 2),
      max 0 (1 - (P.toOuterMeasure Eᶜ).toReal / δ - (P.toOuterMeasure Eᶜ).toReal) *
          (-Real.logb 2 ((2 : ℝ) ^ (-(r : ℝ)) + L / (1 - δ))) ≤
        condEntropyRVBits (P.map fun p ↦ (linearHash A (emb p.1), p.2)) Prod.fst Prod.snd := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have hE_supp : ∃ p ∈ E, p ∈ P.support := by
    rcases hE_nonempty.2 with ⟨p, hpE, hpP⟩
    exact ⟨p, hpE, (P.mem_support_iff p).2 hpP⟩
  let PE : PMF (S × Z) := P.filter E hE_supp
  have hPE_pos : 0 < (P.toOuterMeasure E).toReal := by
    rcases hE_nonempty.2 with ⟨p₀, hp₀E, hp₀P⟩
    rw [PMF.toReal_toOuterMeasure_apply_fintype]
    have hle_sum : E.indicator (fun a ↦ (P a).toReal) p₀ ≤
        ∑ p : S × Z, E.indicator (fun a ↦ (P a).toReal) p :=
      Finset.single_le_sum (f := fun p ↦ E.indicator (fun a ↦ (P a).toReal) p)
        (fun p _ ↦ by by_cases hp : p ∈ E <;> simp [hp]) (Finset.mem_univ p₀)
    rw [Set.indicator_of_mem hp₀E] at hle_sum
    exact lt_of_lt_of_le (ENNReal.toReal_pos hp₀P (P.apply_ne_top p₀)) hle_sum
  have hPE_ne0 : P.toOuterMeasure E ≠ 0 := by
    intro h0
    have h0' : (P.toOuterMeasure E).toReal = 0 := by simp [h0]
    linarith
  have hPE_denom : (∑' a : S × Z, E.indicator (⇑P) a) = P.toOuterMeasure E :=
    (PMF.toOuterMeasure_apply P E).symm
  have hPE_apply : ∀ p : S × Z, (PE p).toReal =
      (if p ∈ E then (P p).toReal else 0) / (P.toOuterMeasure E).toReal := by
    intro p
    change ((P.filter E hE_supp) p).toReal = _
    rw [PMF.filter_apply, hPE_denom, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv]
    by_cases hp : p ∈ E <;> simp [hp]
  let pBad : Z → ℝ := fun z ↦ ∑ s : S, if (s, z) ∈ E then 0 else (P (s, z)).toReal
  have hpBad_nonneg : ∀ z : Z, 0 ≤ pBad z := fun z ↦
    Finset.sum_nonneg fun s _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
  have hpBad_sum : (∑ z : Z, pBad z) = (P.toOuterMeasure Eᶜ).toReal := by
    rw [PMF.toReal_toOuterMeasure_apply_fintype, Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    dsimp only [pBad]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hp : (s, z) ∈ E
    · have hcp : (s, z) ∉ Eᶜ := not_not.mpr hp
      simp [hp, hcp]
    · have hcp : (s, z) ∈ Eᶜ := hp
      simp [hp, hcp]
  let G : Finset Z := Finset.univ.filter fun z : Z ↦
    pBad z ≤ δ * (P.map Prod.snd z).toReal ∧ P.map Prod.snd z ≠ 0
  have hPZ_apply : ∀ z : Z, (P.map Prod.snd z).toReal = ∑ s : S, (P (s, z)).toReal := by
    intro z
    rw [pmf_map_snd_apply_sum P z, ENNReal.toReal_sum fun _ _ ↦ P.apply_ne_top _]
  have hPEZ_apply : ∀ z : Z, (PE.map Prod.snd z).toReal =
      ((P.map Prod.snd z).toReal - pBad z) / (P.toOuterMeasure E).toReal := by
    intro z
    rw [pmf_map_snd_apply_sum PE z, ENNReal.toReal_sum fun _ _ ↦ PE.apply_ne_top _]
    simp_rw [hPE_apply, ← Finset.sum_div]
    congr 1
    rw [hPZ_apply]
    dsimp only [pBad]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> ring
  have hG_mass_raw :
      max 0 (1 - (P.toOuterMeasure Eᶜ).toReal / δ - (P.toOuterMeasure Eᶜ).toReal) ≤
        (P.toOuterMeasure E).toReal * ∑ z ∈ G, (PE.map Prod.snd z).toReal := by
    have hnotG_PZ : ∑ z ∈ Finset.univ.filter (fun z : Z ↦
        ¬ (pBad z ≤ δ * (P.map Prod.snd z).toReal ∧ P.map Prod.snd z ≠ 0)),
        (P.map Prod.snd z).toReal ≤ (P.toOuterMeasure Eᶜ).toReal / δ := by
      calc ∑ z ∈ Finset.univ.filter (fun z : Z ↦
              ¬ (pBad z ≤ δ * (P.map Prod.snd z).toReal ∧ P.map Prod.snd z ≠ 0)),
            (P.map Prod.snd z).toReal
        _ ≤ ∑ z ∈ Finset.univ.filter (fun z : Z ↦
              ¬ (pBad z ≤ δ * (P.map Prod.snd z).toReal ∧ P.map Prod.snd z ≠ 0)),
            pBad z / δ := by
            refine Finset.sum_le_sum fun z hz ↦ ?_
            have hnot := (Finset.mem_filter.mp hz).2
            by_cases hz0 : P.map Prod.snd z = 0
            · simp [hz0, div_nonneg (hpBad_nonneg z) hδ0.le]
            · have hgt : δ * (P.map Prod.snd z).toReal < pBad z := by
                by_contra hle
                exact hnot ⟨not_lt.mp hle, hz0⟩
              rw [le_div_iff₀ hδ0, mul_comm]
              exact hgt.le
        _ ≤ ∑ z : Z, pBad z / δ :=
            Finset.sum_le_univ_sum_of_nonneg fun z ↦ div_nonneg (hpBad_nonneg z) hδ0.le
        _ = (P.toOuterMeasure Eᶜ).toReal / δ := by rw [← Finset.sum_div, hpBad_sum]
    have hG_PZ : 1 - (P.toOuterMeasure Eᶜ).toReal / δ ≤ ∑ z ∈ G, (P.map Prod.snd z).toReal := by
      have hsplit : (∑ z ∈ G, (P.map Prod.snd z).toReal) +
          (∑ z ∈ Finset.univ.filter (fun z : Z ↦
            ¬ (pBad z ≤ δ * (P.map Prod.snd z).toReal ∧ P.map Prod.snd z ≠ 0)),
            (P.map Prod.snd z).toReal) = 1 := by
        rw [Finset.sum_filter_add_sum_filter_not, (P.map Prod.snd).sum_toReal_eq_one]
      linarith
    have hpBad_G_le : ∑ z ∈ G, pBad z ≤ ∑ z : Z, pBad z :=
      Finset.sum_le_univ_sum_of_nonneg hpBad_nonneg
    rw [hpBad_sum] at hpBad_G_le
    have hsum_eq : (P.toOuterMeasure E).toReal * ∑ z ∈ G, (PE.map Prod.snd z).toReal =
        ∑ z ∈ G, ((P.map Prod.snd z).toReal - pBad z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [hPEZ_apply, mul_div_cancel₀ _ hPE_pos.ne']
    have hsum_nn : 0 ≤ ∑ z ∈ G, ((P.map Prod.snd z).toReal - pBad z) :=
      Finset.sum_nonneg fun z hz ↦ by
        have hle := (Finset.mem_filter.mp hz).2.1
        nlinarith [ENNReal.toReal_nonneg (a := P.map Prod.snd z)]
    have hsum_lb : 1 - (P.toOuterMeasure Eᶜ).toReal / δ - (P.toOuterMeasure Eᶜ).toReal ≤
        ∑ z ∈ G, ((P.map Prod.snd z).toReal - pBad z) := by
      rw [Finset.sum_sub_distrib]
      linarith
    rw [hsum_eq]
    exact max_le hsum_nn hsum_lb
  have hG_cond_bound : ∀ z ∈ G, ∀ s : S,
      (PE (s, z)).toReal ≤ (L / (1 - δ)) * (PE.map Prod.snd z).toReal := by
    intro z hz s
    obtain ⟨hpBad_le, hz_ne⟩ := (Finset.mem_filter.mp hz).2
    have hz_pos : 0 < (P.map Prod.snd z).toReal :=
      ENNReal.toReal_pos hz_ne (PMF.apply_ne_top _ _)
    have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
    have hsub_nn : 0 ≤ (P.map Prod.snd z).toReal - pBad z := by nlinarith
    have hnum : (if (s, z) ∈ E then (P (s, z)).toReal else 0) ≤
        (L / (1 - δ)) * ((P.map Prod.snd z).toReal - pBad z) := by
      by_cases hsz : (s, z) ∈ E
      · simp only [hsz, ↓reduceIte]
        have hP_le : (P (s, z)).toReal ≤ L * (P.map Prod.snd z).toReal := hbound (s, z) hsz
        have hPZ_le : (1 - δ) * (P.map Prod.snd z).toReal ≤ (P.map Prod.snd z).toReal - pBad z := by
          linarith
        calc (P (s, z)).toReal
          _ ≤ L * (P.map Prod.snd z).toReal := hP_le
          _ = (L / (1 - δ)) * ((1 - δ) * (P.map Prod.snd z).toReal) := by
              field_simp [h1δ_pos.ne']
          _ ≤ (L / (1 - δ)) * ((P.map Prod.snd z).toReal - pBad z) :=
              mul_le_mul_of_nonneg_left hPZ_le (div_nonneg hL.le h1δ_pos.le)
      · simp only [hsz, ↓reduceIte]
        exact mul_nonneg (div_nonneg hL.le h1δ_pos.le) hsub_nn
    rw [hPE_apply, hPEZ_apply, div_eq_mul_inv, div_eq_mul_inv]
    calc (if (s, z) ∈ E then (P (s, z)).toReal else 0) * (P.toOuterMeasure E).toReal⁻¹
      _ ≤ ((L / (1 - δ)) * ((P.map Prod.snd z).toReal - pBad z)) *
            (P.toOuterMeasure E).toReal⁻¹ :=
          mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hPE_pos.le)
      _ = (L / (1 - δ)) * (((P.map Prod.snd z).toReal - pBad z) *
            (P.toOuterMeasure E).toReal⁻¹) := by ring
  let QA : Matrix (Fin r) (Fin d) (ZMod 2) → PMF ((Fin r → ZMod 2) × Z) :=
    fun A ↦ P.map fun p ↦ (linearHash A (emb p.1), p.2)
  let QEA : Matrix (Fin r) (Fin d) (ZMod 2) → PMF ((Fin r → ZMod 2) × Z) :=
    fun A ↦ PE.map fun p ↦ (linearHash A (emb p.1), p.2)
  have hP_ge_PE : ∀ A : Matrix (Fin r) (Fin d) (ZMod 2),
      (P.toOuterMeasure E).toReal * condEntropyRVBits (QEA A) Prod.fst Prod.snd ≤
        condEntropyRVBits (QA A) Prod.fst Prod.snd := by
    intro A
    have h1 : condEntropyRVBits (QA A) Prod.fst Prod.snd =
        condEntropyRVBits P (fun p ↦ linearHash A (emb p.1)) Prod.snd := by
      simp only [condEntropyRVBits_def, QA, PMF.map_comp]; rfl
    have h2 : condEntropyRVBits P (fun p ↦ linearHash A (emb p.1))
          (fun p ↦ (decide (p ∈ E), p.2)) ≤
        condEntropyRVBits P (fun p ↦ linearHash A (emb p.1)) Prod.snd :=
      condEntropyRVBits_prod_right_le P (fun p ↦ linearHash A (emb p.1))
        (fun p ↦ decide (p ∈ E)) Prod.snd
    rw [h1]
    refine le_trans ?_ h2
    let R : PMF ((Fin r → ZMod 2) × Bool × Z) :=
      P.map fun p ↦ (linearHash A (emb p.1), decide (p ∈ E), p.2)
    have h3 : condEntropyRVBits P (fun p ↦ linearHash A (emb p.1))
          (fun p ↦ (decide (p ∈ E), p.2)) =
        condEntropyRVBits R Prod.fst Prod.snd := by
      simp only [condEntropyRVBits_def, R, PMF.map_comp]; rfl
    rw [h3, condEntropyRVBits_eq_sum_fiber R, condEntropyRVBits_eq_sum_fiber (QEA A)]
    have hsplit_bz : (∑ bz : Bool × Z, if hbz : R.map Prod.snd bz ≠ 0 then
          (R.map Prod.snd bz).toReal * entropyRVBits (R.fiberCond Prod.snd bz hbz) Prod.fst
        else 0) =
        (∑ z : Z, if htz : R.map Prod.snd (true, z) ≠ 0 then
          (R.map Prod.snd (true, z)).toReal *
            entropyRVBits (R.fiberCond Prod.snd (true, z) htz) Prod.fst else 0) +
        (∑ z : Z, if hfz : R.map Prod.snd (false, z) ≠ 0 then
          (R.map Prod.snd (false, z)).toReal *
            entropyRVBits (R.fiberCond Prod.snd (false, z) hfz) Prod.fst else 0) := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
    rw [hsplit_bz]
    have hfalse_nn : 0 ≤ ∑ z : Z, if hfz : R.map Prod.snd (false, z) ≠ 0 then
        (R.map Prod.snd (false, z)).toReal *
          entropyRVBits (R.fiberCond Prod.snd (false, z) hfz) Prod.fst else 0 :=
      Finset.sum_nonneg fun z _ ↦ by
        split_ifs
        · exact mul_nonneg ENNReal.toReal_nonneg (entropyRVBits_nonneg _ _)
        · exact le_rfl
    refine le_trans ?_ (le_add_of_nonneg_right hfalse_nn)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    have hRsnd_eq : R.map Prod.snd (true, z) =
        P.toOuterMeasure E * ((QEA A).map Prod.snd z) := by
      have ha1 : R.map Prod.snd (true, z) =
          ∑ p : S × Z, if p ∈ E ∧ p.2 = z then P p else 0 := by
        have hRsnd : R.map Prod.snd = P.map fun p ↦ (decide (p ∈ E), p.2) := by
          rw [PMF.map_comp]; rfl
        rw [hRsnd, PMF.map_apply, tsum_fintype_uncond]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hpE : p ∈ E <;> by_cases hpz : p.2 = z <;> simp [hpE, hpz, Ne.symm]
      have ha2 : (QEA A).map Prod.snd z = ∑ p : S × Z, if p.2 = z then PE p else 0 := by
        have hQsnd : (QEA A).map Prod.snd = PE.map Prod.snd := by
          rw [PMF.map_comp]; rfl
        rw [hQsnd, PMF.map_apply, tsum_fintype_uncond]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hpz : p.2 = z <;> simp [hpz, Ne.symm]
      rw [ha1, ha2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hpE : p ∈ E <;> by_cases hpz : p.2 = z
      · simp only [hpE, hpz, and_self, ↓reduceIte]
        change P p = P.toOuterMeasure E * (P.filter E hE_supp) p
        rw [PMF.filter_apply, hPE_denom, Set.indicator_of_mem hpE, mul_left_comm,
          ENNReal.mul_inv_cancel hPE_ne0 (P.toOuterMeasure_apply_ne_top E), mul_one]
      · simp [hpz]
      · simp only [hpE, hpz, false_and, ↓reduceIte]
        have hzero : (P.filter E hE_supp) p = 0 := PMF.filter_apply_eq_zero_of_notMem hE_supp hpE
        change 0 = P.toOuterMeasure E * (P.filter E hE_supp) p
        rw [hzero, mul_zero]
      · simp [hpz]
    have hiff_nz : R.map Prod.snd (true, z) ≠ 0 ↔ (QEA A).map Prod.snd z ≠ 0 := by
      rw [hRsnd_eq, mul_ne_zero_iff, and_iff_right hPE_ne0]
    by_cases hqz : (QEA A).map Prod.snd z = 0
    · have hrz : R.map Prod.snd (true, z) = 0 := by rw [hRsnd_eq, hqz, mul_zero]
      simp [hqz, hrz]
    · have hrz : R.map Prod.snd (true, z) ≠ 0 := hiff_nz.mpr hqz
      rw [dite_eq_left hrz, dite_eq_left hqz]
      have hfib_fst : (R.fiberCond Prod.snd (true, z) hrz).map Prod.fst =
          ((QEA A).fiberCond Prod.snd z hqz).map Prod.fst := by
        ext w
        have hL_sum : (R.fiberCond Prod.snd (true, z) hrz).map Prod.fst w =
            R (w, true, z) * (R.map Prod.snd (true, z))⁻¹ := by
          rw [PMF.map_apply, tsum_fintype_uncond, Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
          simp only [PMF.fiberCond_apply, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]
          rw [Finset.sum_eq_single w]
          · simp only [↓reduceIte, Fintype.sum_bool]
            rw [Finset.sum_eq_single z]
            · simp
            · intro z' _ hz'
              rw [ite_eq_right_iff.mpr fun h ↦ absurd (Prod.ext_iff.mp h).2 hz', zero_mul]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ z))
          · intro w' _ hw'
            exact Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun z' _ ↦
              ite_eq_right_iff.mpr fun h ↦ absurd h.symm hw'
          · intro hmem; exact False.elim (hmem (Finset.mem_univ w))
        have hR_sum : ((QEA A).fiberCond Prod.snd z hqz).map Prod.fst w =
            QEA A (w, z) * ((QEA A).map Prod.snd z)⁻¹ := by
          rw [PMF.map_apply, tsum_fintype_uncond, Fintype.sum_prod_type]
          simp only [PMF.fiberCond_apply, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]
          rw [Finset.sum_eq_single w]
          · simp only [↓reduceIte]
            rw [Finset.sum_eq_single z]
            · simp
            · intro z' _ hz'
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz', zero_mul]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ z))
          · intro w' _ hw'
            exact Finset.sum_eq_zero fun z' _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hw'
          · intro hmem; exact False.elim (hmem (Finset.mem_univ w))
        rw [hL_sum, hR_sum, hRsnd_eq]
        have hRw : R (w, true, z) = P.toOuterMeasure E * QEA A (w, z) := by
          have ha1 : R (w, true, z) =
              ∑ p : S × Z, if linearHash A (emb p.1) = w ∧ p ∈ E ∧ p.2 = z then P p else 0 := by
            rw [PMF.map_apply, tsum_fintype_uncond]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            by_cases hw : linearHash A (emb p.1) = w <;>
              by_cases hpE : p ∈ E <;> by_cases hpz : p.2 = z <;>
              simp [hw, hpE, hpz, Ne.symm]
          have ha2 : QEA A (w, z) =
              ∑ p : S × Z, if linearHash A (emb p.1) = w ∧ p.2 = z then PE p else 0 := by
            rw [PMF.map_apply, tsum_fintype_uncond]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            by_cases hw : linearHash A (emb p.1) = w <;> by_cases hpz : p.2 = z <;>
              simp [hw, hpz, Ne.symm]
          rw [ha1, ha2, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases hw : linearHash A (emb p.1) = w <;>
            by_cases hpE : p ∈ E <;> by_cases hpz : p.2 = z
          · simp only [hw, hpE, hpz, and_self, ↓reduceIte]
            change P p = P.toOuterMeasure E * (P.filter E hE_supp) p
            rw [PMF.filter_apply, hPE_denom, Set.indicator_of_mem hpE, mul_left_comm,
              ENNReal.mul_inv_cancel hPE_ne0 (P.toOuterMeasure_apply_ne_top E), mul_one]
          · simp [hw, hpz]
          · simp only [hw, hpE, hpz, and_true, and_false, ↓reduceIte]
            have hzero : (P.filter E hE_supp) p = 0 :=
              PMF.filter_apply_eq_zero_of_notMem hE_supp hpE
            change 0 = P.toOuterMeasure E * (P.filter E hE_supp) p
            rw [hzero, mul_zero]
          · simp [hw, hpz]
          · simp [hw]
          · simp [hw]
          · simp [hw]
          · simp [hw]
        rw [hRw, ENNReal.mul_inv (Or.inl hPE_ne0) (Or.inl (P.toOuterMeasure_apply_ne_top E)),
          mul_assoc, mul_left_comm (QEA A (w, z)), ← mul_assoc,
          ENNReal.mul_inv_cancel hPE_ne0 (P.toOuterMeasure_apply_ne_top E), one_mul]
      have hent_eq : entropyRVBits (R.fiberCond Prod.snd (true, z) hrz) Prod.fst =
          entropyRVBits ((QEA A).fiberCond Prod.snd z hqz) Prod.fst := by
        rw [entropyRVBits_def, entropyRVBits_def, hfib_fst]
      rw [hent_eq, hRsnd_eq, ENNReal.toReal_mul, mul_assoc]
  by_cases hα : 1 - (P.toOuterMeasure Eᶜ).toReal / δ - (P.toOuterMeasure Eᶜ).toReal ≤ 0
  · refine ⟨0, ?_⟩
    rw [max_eq_left hα, zero_mul]
    exact condEntropyRVBits_nonneg _ _ _
  have hα_pos : 0 < 1 - (P.toOuterMeasure Eᶜ).toReal / δ - (P.toOuterMeasure Eᶜ).toReal :=
    lt_of_not_ge hα
  by_cases hβ : 1 ≤ (2 : ℝ) ^ (-(r : ℝ)) + L / (1 - δ)
  · refine ⟨0, ?_⟩
    have hlog_nn : 0 ≤ Real.logb 2 ((2 : ℝ) ^ (-(r : ℝ)) + L / (1 - δ)) :=
      Real.logb_nonneg (by norm_num) hβ
    have hneg_le : -Real.logb 2 ((2 : ℝ) ^ (-(r : ℝ)) + L / (1 - δ)) ≤ 0 :=
      neg_nonpos.mpr hlog_nn
    have hprod_le : max 0 (1 - (P.toOuterMeasure Eᶜ).toReal / δ -
        (P.toOuterMeasure Eᶜ).toReal) *
        (-Real.logb 2 ((2 : ℝ) ^ (-(r : ℝ)) + L / (1 - δ))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_max_left _ _) hneg_le
    exact hprod_le.trans (condEntropyRVBits_nonneg _ _ _)
  have hβ_lt : (2 : ℝ) ^ (-(r : ℝ)) + L / (1 - δ) < 1 := lt_of_not_ge hβ
  have hQEA_snd : ∀ A : Matrix (Fin r) (Fin d) (ZMod 2), (QEA A).map Prod.snd = PE.map Prod.snd :=
    fun A ↦ by rw [PMF.map_comp]; rfl
  have hz_PE : ∀ z ∈ G, PE.map Prod.snd z ≠ 0 := by
    intro z hz
    obtain ⟨hpBad_le, hz_ne⟩ := (Finset.mem_filter.mp hz).2
    have hz_pos : 0 < (P.map Prod.snd z).toReal :=
      ENNReal.toReal_pos hz_ne (PMF.apply_ne_top _ _)
    have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
    have hPEz_pos : 0 < (PE.map Prod.snd z).toReal := by
      rw [hPEZ_apply]
      exact div_pos (by nlinarith) hPE_pos
    intro h0
    rw [h0, ENNReal.toReal_zero] at hPEz_pos
    exact lt_irrefl _ hPEz_pos
  let WG : ℝ := ∑ z ∈ G, (PE.map Prod.snd z).toReal
  have hWG_pos : 0 < WG := by
    have hprod_pos : 0 < (P.toOuterMeasure E).toReal * WG :=
      lt_of_lt_of_le (lt_of_lt_of_le hα_pos (le_max_right _ _)) hG_mass_raw
    exact pos_of_mul_pos_right hprod_pos hPE_pos.le
  let pCond : Z → S → ℝ := fun z s ↦ (PE (s, z)).toReal / (PE.map Prod.snd z).toReal
  have hpCond_nn : ∀ z ∈ G, ∀ s : S, 0 ≤ pCond z s := fun z _ s ↦
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hpCond_sum : ∀ z ∈ G, ∑ s : S, pCond z s = 1 := by
    intro z hz
    have hz_pos : 0 < (PE.map Prod.snd z).toReal :=
      ENNReal.toReal_pos (hz_PE z hz) (PMF.apply_ne_top _ _)
    dsimp only [pCond]
    rw [← Finset.sum_div, ← ENNReal.toReal_sum (fun _ _ ↦ PE.apply_ne_top _),
      ← pmf_map_snd_apply_sum PE z, div_self hz_pos.ne']
  have hpCond_le : ∀ z ∈ G, ∀ s : S, pCond z s ≤ L / (1 - δ) := by
    intro z hz s
    have hz_pos : 0 < (PE.map Prod.snd z).toReal :=
      ENNReal.toReal_pos (hz_PE z hz) (PMF.apply_ne_top _ _)
    exact (div_le_iff₀ hz_pos).mpr (hG_cond_bound z hz s)
  let coll : Matrix (Fin r) (Fin d) (ZMod 2) → Z → ℝ := fun A z ↦
    ∑ y : Fin r → ZMod 2, (∑ s : S, if linearHash A (emb s) = y then pCond z s else 0) ^ 2
  have hcoll_eq_fib : ∀ (A : Matrix (Fin r) (Fin d) (ZMod 2)) (z : Z) (hz : z ∈ G),
      (∑ y : Fin r → ZMod 2,
        ((((QEA A).fiberCond Prod.snd z (hQEA_snd A ▸ hz_PE z hz)).map Prod.fst) y).toReal ^ 2) =
      coll A z := by
    intro A z hz
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    congr 1
    have hqz : (QEA A).map Prod.snd z ≠ 0 := hQEA_snd A ▸ hz_PE z hz
    have hfib_y : (((QEA A).fiberCond Prod.snd z hqz).map Prod.fst) y =
        QEA A (y, z) * ((QEA A).map Prod.snd z)⁻¹ := by
      rw [PMF.map_apply, tsum_fintype_uncond, Fintype.sum_prod_type]
      simp only [PMF.fiberCond_apply, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]
      rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single z]
        · simp
        · intro z' _ hz'; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz', zero_mul]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ z))
      · intro y' _ hy'
        exact Finset.sum_eq_zero fun z' _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hy'
      · intro hmem; exact False.elim (hmem (Finset.mem_univ y))
    have hQEA_yz : (QEA A (y, z)).toReal =
        ∑ s : S, if linearHash A (emb s) = y then (PE (s, z)).toReal else 0 := by
      have h1 : QEA A (y, z) = ∑ s : S, if linearHash A (emb s) = y then PE (s, z) else 0 := by
        rw [PMF.map_apply, tsum_fintype_uncond, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_eq_single z]
        · by_cases hs : linearHash A (emb s) = y <;> simp [hs, Ne.symm]
        · intro z' _ hz'
          split_ifs with h
          · exact False.elim (hz' (Prod.ext_iff.mp h).2.symm)
          · rfl
        · intro hmem; exact False.elim (hmem (Finset.mem_univ z))
      rw [h1, ENNReal.toReal_sum fun _ _ ↦ by
        split_ifs <;> [exact PE.apply_ne_top _; exact by simp]]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> simp
    rw [hfib_y, ENNReal.toReal_mul, ENNReal.toReal_inv, ← div_eq_mul_inv, hQEA_yz, hQEA_snd A,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> simp [pCond]
  let μ : Z → ℝ := fun z ↦ (PE.map Prod.snd z).toReal / WG
  have hμ_nn : ∀ z ∈ G, 0 ≤ μ z := fun z _ ↦ div_nonneg ENNReal.toReal_nonneg hWG_pos.le
  have hμ_sum : ∑ z ∈ G, μ z = 1 := by
    dsimp only [μ]
    rw [← Finset.sum_div, div_self hWG_pos.ne']
  let N : ℝ := Fintype.card (Matrix (Fin r) (Fin d) (ZMod 2))
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have havg_coll :
      ∑ A : Matrix (Fin r) (Fin d) (ZMod 2), (∑ z ∈ G, μ z * coll A z) ≤
        ∑ _A : Matrix (Fin r) (Fin d) (ZMod 2), ((2 : ℝ) ^ (-(r : ℝ)) + L / (1 - δ)) := by
    rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpt_z : ∀ z ∈ G,
        (∑ A : Matrix (Fin r) (Fin d) (ZMod 2), μ z * coll A z) ≤
          μ z * (N * ((2 : ℝ) ^ (-(r : ℝ)) + L / (1 - δ))) := fun z hz ↦ by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hμ_nn z hz)
      have hdiv := (div_le_iff₀ hN_pos).mp
        (linearHash_coll_avg_le emb (pCond z) (hpCond_nn z hz) (hpCond_sum z hz)
          (hpCond_le z hz))
      linarith
    calc ∑ z ∈ G, ∑ A : Matrix (Fin r) (Fin d) (ZMod 2), μ z * coll A z
      _ ≤ ∑ z ∈ G, μ z * (N * ((2 : ℝ) ^ (-(r : ℝ)) + L / (1 - δ))) :=
          Finset.sum_le_sum fun z hz ↦ hpt_z z hz
      _ = (∑ z ∈ G, μ z) * (N * ((2 : ℝ) ^ (-(r : ℝ)) + L / (1 - δ))) :=
          (Finset.sum_mul _ _ _).symm
      _ = N * ((2 : ℝ) ^ (-(r : ℝ)) + L / (1 - δ)) := by rw [hμ_sum, one_mul]
  obtain ⟨A, _, hA_coll⟩ := Finset.exists_le_of_sum_le
    (Finset.univ_nonempty (α := Matrix (Fin r) (Fin d) (ZMod 2))) havg_coll
  refine ⟨A, ?_⟩
  have hcoll_pos : ∀ z ∈ G, 0 < coll A z := by
    intro z hz
    rw [← hcoll_eq_fib A z hz]
    let qAz := ((QEA A).fiberCond Prod.snd z (hQEA_snd A ▸ hz_PE z hz)).map Prod.fst
    obtain ⟨y₀, hy₀⟩ := qAz.support_nonempty
    have hy₀_pos : 0 < (qAz y₀).toReal ^ 2 :=
      sq_pos_of_pos (ENNReal.toReal_pos ((qAz.mem_support_iff y₀).mp hy₀) (qAz.apply_ne_top y₀))
    exact lt_of_lt_of_le hy₀_pos
      (Finset.single_le_sum (f := fun y ↦ (qAz y).toReal ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ y₀))
  have havg_pos : 0 < ∑ z ∈ G, μ z * coll A z := by
    have hne : ∑ z ∈ G, μ z ≠ 0 := by rw [hμ_sum]; exact one_ne_zero
    obtain ⟨z₀, hz₀, hμz₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hμz₀_pos : 0 < μ z₀ := lt_of_le_of_ne (hμ_nn z₀ hz₀) (Ne.symm hμz₀)
    have hterm_pos : 0 < μ z₀ * coll A z₀ := mul_pos hμz₀_pos (hcoll_pos z₀ hz₀)
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (f := fun z ↦ μ z * coll A z)
        (fun z hz ↦ mul_nonneg (hμ_nn z hz) (hcoll_pos z hz).le) hz₀)
  have hjen : ∑ z ∈ G, μ z * Real.log (coll A z) ≤ Real.log (∑ z ∈ G, μ z * coll A z) := by
    simpa only [smul_eq_mul] using
      strictConcaveOn_log_Ioi.concaveOn.le_map_sum hμ_nn hμ_sum (fun z hz ↦ hcoll_pos z hz)
  have hlog_le : Real.log (∑ z ∈ G, μ z * coll A z) ≤
      Real.log ((2 : ℝ) ^ (-(r : ℝ)) + L / (1 - δ)) :=
    Real.log_le_log havg_pos hA_coll
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_avg : -Real.logb 2 ((2 : ℝ) ^ (-(r : ℝ)) + L / (1 - δ)) ≤
      ∑ z ∈ G, μ z * (-Real.logb 2 (coll A z)) := by
    have hcomb : ∑ z ∈ G, μ z * Real.log (coll A z) ≤
        Real.log ((2 : ℝ) ^ (-(r : ℝ)) + L / (1 - δ)) := hjen.trans hlog_le
    rw [Real.logb]
    calc -(Real.log ((2 : ℝ) ^ (-(r : ℝ)) + L / (1 - δ)) / Real.log 2)
      _ = (-Real.log ((2 : ℝ) ^ (-(r : ℝ)) + L / (1 - δ))) / Real.log 2 := by ring
      _ ≤ (-∑ z ∈ G, μ z * Real.log (coll A z)) / Real.log 2 :=
          div_le_div_of_nonneg_right (neg_le_neg hcomb) hlog2.le
      _ = ∑ z ∈ G, μ z * (-Real.logb 2 (coll A z)) := by
          rw [← Finset.sum_neg_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Real.logb]; ring
  have hWG_ent : WG * (-Real.logb 2 ((2 : ℝ) ^ (-(r : ℝ)) + L / (1 - δ))) ≤
      condEntropyRVBits (QEA A) Prod.fst Prod.snd := by
    have hstep1 : WG * (-Real.logb 2 ((2 : ℝ) ^ (-(r : ℝ)) + L / (1 - δ))) ≤
        ∑ z ∈ G, (PE.map Prod.snd z).toReal * (-Real.logb 2 (coll A z)) := by
      calc WG * (-Real.logb 2 ((2 : ℝ) ^ (-(r : ℝ)) + L / (1 - δ)))
        _ ≤ WG * ∑ z ∈ G, μ z * (-Real.logb 2 (coll A z)) :=
            mul_le_mul_of_nonneg_left hlogb_avg hWG_pos.le
        _ = ∑ z ∈ G, (PE.map Prod.snd z).toReal * (-Real.logb 2 (coll A z)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            dsimp only [μ]
            field_simp [hWG_pos.ne']
    have hstep2 : ∑ z ∈ G, (PE.map Prod.snd z).toReal * (-Real.logb 2 (coll A z)) ≤
        ∑ z ∈ G, if hqz : (QEA A).map Prod.snd z ≠ 0 then
          ((QEA A).map Prod.snd z).toReal *
            entropyRVBits ((QEA A).fiberCond Prod.snd z hqz) Prod.fst
        else 0 := by
      refine Finset.sum_le_sum fun z hz ↦ ?_
      have hqz : (QEA A).map Prod.snd z ≠ 0 := hQEA_snd A ▸ hz_PE z hz
      rw [dite_eq_left hqz, hQEA_snd A]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [← hcoll_eq_fib A z hz]
      have hent : entropyRVBits (((QEA A).fiberCond Prod.snd z hqz).map Prod.fst) id =
          entropyRVBits ((QEA A).fiberCond Prod.snd z hqz) Prod.fst := by
        rw [entropyRVBits_def, entropyRVBits_def, PMF.map_id]
      rw [← hent]
      exact pmfRenyiTwo_le_entropyBits _
    have hstep3 : (∑ z ∈ G, if hqz : (QEA A).map Prod.snd z ≠ 0 then
          ((QEA A).map Prod.snd z).toReal *
            entropyRVBits ((QEA A).fiberCond Prod.snd z hqz) Prod.fst
        else 0) ≤ condEntropyRVBits (QEA A) Prod.fst Prod.snd := by
      rw [condEntropyRVBits_eq_sum_fiber]
      refine Finset.sum_le_univ_sum_of_nonneg fun z ↦ ?_
      split_ifs
      · exact mul_nonneg ENNReal.toReal_nonneg (entropyRVBits_nonneg _ _)
      · exact le_rfl
    exact hstep1.trans (hstep2.trans hstep3)
  have hβ_pos : 0 < -Real.logb 2 ((2 : ℝ) ^ (-(r : ℝ)) + L / (1 - δ)) := by
    have harg_pos : 0 < (2 : ℝ) ^ (-(r : ℝ)) + L / (1 - δ) := by
      have : 0 < L / (1 - δ) := div_pos hL (sub_pos.mpr hδ1)
      positivity
    exact neg_pos.mpr (Real.logb_neg (by norm_num) harg_pos hβ_lt)
  calc max 0 (1 - (P.toOuterMeasure Eᶜ).toReal / δ - (P.toOuterMeasure Eᶜ).toReal) *
        (-Real.logb 2 ((2 : ℝ) ^ (-(r : ℝ)) + L / (1 - δ)))
    _ ≤ ((P.toOuterMeasure E).toReal * WG) *
          (-Real.logb 2 ((2 : ℝ) ^ (-(r : ℝ)) + L / (1 - δ))) :=
        mul_le_mul_of_nonneg_right hG_mass_raw hβ_pos.le
    _ = (P.toOuterMeasure E).toReal *
          (WG * (-Real.logb 2 ((2 : ℝ) ^ (-(r : ℝ)) + L / (1 - δ)))) := by ring
    _ ≤ (P.toOuterMeasure E).toReal * condEntropyRVBits (QEA A) Prod.fst Prod.snd :=
        mul_le_mul_of_nonneg_left hWG_ent hPE_pos.le
    _ ≤ condEntropyRVBits (QA A) Prod.fst Prod.snd := hP_ge_PE A

/-- Specialization of `exists_linearHash_condEntropy_ge` when `2^(-r) + L / (1 - δ) ≤ 1`,
removing `max 0` around `1 - P(Eᶜ)/δ - P(Eᶜ)`. -/
theorem exists_linearHash_condEntropy_ge_of_le_one {S Z : Type*} [Finite S] [Fintype Z]
    {d : ℕ} (P : PMF (S × Z)) (emb : S ↪ (Fin d → ZMod 2)) (E : Set (S × Z))
    {L : ℝ} (hL : 0 < L)
    (hbound : ∀ p ∈ E, (P p).toReal ≤ L * (P.map Prod.snd p.2).toReal)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hE_nonempty : E.Nonempty ∧ ∃ p ∈ E, P p ≠ 0) (r : ℕ)
    (hle : (2 : ℝ) ^ (-(r : ℝ)) + L / (1 - δ) ≤ 1) :
    ∃ A : Matrix (Fin r) (Fin d) (ZMod 2),
      (1 - (P.toOuterMeasure Eᶜ).toReal / δ - (P.toOuterMeasure Eᶜ).toReal) *
          (-Real.logb 2 ((2 : ℝ) ^ (-(r : ℝ)) + L / (1 - δ))) ≤
        condEntropyRVBits (P.map fun p ↦ (linearHash A (emb p.1), p.2)) Prod.fst Prod.snd := by
  obtain ⟨A, hA⟩ := exists_linearHash_condEntropy_ge P emb E hL hbound hδ0 hδ1 hE_nonempty r
  have harg_pos : 0 < (2 : ℝ) ^ (-(r : ℝ)) + L / (1 - δ) := by
    have : 0 < L / (1 - δ) := div_pos hL (sub_pos.mpr hδ1)
    positivity
  have hlog_nn : 0 ≤ -Real.logb 2 ((2 : ℝ) ^ (-(r : ℝ)) + L / (1 - δ)) :=
    neg_nonneg.mpr (Real.logb_nonpos (by norm_num) harg_pos.le hle)
  exact ⟨A, (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_nn).trans hA⟩

/-- Explicit non-vacuity and sharpness witness on `Bool`:
1. `pmfRenyiTwo_le_entropyBits` is sharp (`= 1`) on `PMF.uniformFintype Bool`.
2. `linearHash_collision_prob` equals `1 / 2` on distinct vectors in `Fin 1 → ZMod 2`.
3. `exists_linearHash_slepianWolf_error_le` achieves nontrivial error `≤ 1 / 2` for a
   correlated `(Fin 2 → Bool) × Bool` source.
4. `exists_linearHash_condEntropy_ge` certifies positive leftover conditional entropy
   `≥ -log_2(3/4) > 0` for `PMF.uniformFintype ((Fin 2 → Bool) × Bool)`. -/
theorem exists_causalStateHash_witness :
    (-Real.logb 2 (∑ b : Bool, (PMF.uniformFintype Bool b).toReal ^ 2) = 1 ∧
      entropyRVBits (PMF.uniformFintype Bool) id = 1) ∧
    ((∑ A : Matrix (Fin 1) (Fin 1) (ZMod 2),
        if linearHash A (0 : Fin 1 → ZMod 2) = linearHash A (fun _ ↦ 1) then (1 : ℝ) else 0) /
      (Fintype.card (Matrix (Fin 1) (Fin 1) (ZMod 2)) : ℝ) = (2 : ℝ) ^ (-(1 : ℝ))) ∧
    (∃ (A : Matrix (Fin 2) (Fin 2) (ZMod 2))
        (dec : Bool × (Fin 2 → ZMod 2) → (Fin 2 → Bool)),
      ((PMF.uniformFintype (Bool × Bool)).map
          (fun p : Bool × Bool ↦ (fun i : Fin 2 ↦ if i = 0 then p.2 else p.1, p.2))
        |>.toOuterMeasure
          {q | dec (q.2, linearHash A (bitVecEmbed 2 (by decide) q.1)) ≠ q.1}).toReal ≤
        (2 : ℝ) ^ (-(1 : ℝ))) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) (ZMod 2),
      0 < -Real.logb 2 ((2 : ℝ) ^ (-(2 : ℝ)) + (4⁻¹ : ℝ) / (1 - (2⁻¹ : ℝ))) ∧
      -Real.logb 2 ((2 : ℝ) ^ (-(2 : ℝ)) + (4⁻¹ : ℝ) / (1 - (2⁻¹ : ℝ))) ≤
        condEntropyRVBits
          ((PMF.uniformFintype ((Fin 2 → Bool) × Bool)).map
            fun p ↦ (linearHash A (bitVecEmbed 2 (by decide) p.1), p.2))
          Prod.fst Prod.snd) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · have hsum : (∑ b : Bool, (PMF.uniformFintype Bool b).toReal ^ 2) = (2 : ℝ) ^ (-1 : ℝ) := by
        rw [Fintype.sum_bool]
        simp only [PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
          ENNReal.toReal_ofNat]
        norm_num
      rw [hsum, Real.logb_rpow (by norm_num) (by norm_num)]
      ring
    · exact entropyRVBits_uniformFintype_bool
  · have hne : (0 : Fin 1 → ZMod 2) ≠ fun _ ↦ 1 := fun h ↦ by
      have h0 : (0 : ZMod 2) = 1 := congrFun h 0
      revert h0; decide
    simpa using linearHash_collision_prob 1 1 hne
  · let f : Bool × Bool → (Fin 2 → Bool) × Bool :=
      fun p ↦ (fun i : Fin 2 ↦ if i = 0 then p.2 else p.1, p.2)
    let P₁ : PMF ((Fin 2 → Bool) × Bool) := (PMF.uniformFintype (Bool × Bool)).map f
    let E₁ : Set ((Fin 2 → Bool) × Bool) := {q | q.1 0 = q.2}
    let emb₂ : (Fin 2 → Bool) ↪ (Fin 2 → ZMod 2) :=
      bitVecEmbed 2 (by simp)
    have hK : ∀ z : Bool, {s : Fin 2 → Bool | (s, z) ∈ E₁}.ncard ≤ 2 := by
      intro z
      have hsub : {s : Fin 2 → Bool | (s, z) ∈ E₁} ⊆
          (Finset.univ.filter fun s : Fin 2 → Bool ↦ s 0 = z : Finset (Fin 2 → Bool)) := by
        intro s hs; simpa [E₁] using hs
      have hle := Set.ncard_le_ncard hsub
      rw [Set.ncard_coe_finset] at hle
      have hcard : (Finset.univ.filter fun s : Fin 2 → Bool ↦ s 0 = z).card = 2 := by
        cases z <;> decide
      exact hle.trans_eq hcard
    obtain ⟨A, dec, hA⟩ := exists_linearHash_slepianWolf_error_le P₁ emb₂ E₁ 2 hK 2
    have hEc : (P₁.toOuterMeasure E₁ᶜ).toReal = 0 := by
      have h0 : P₁.toOuterMeasure E₁ᶜ = 0 := by
        rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_compl_right_iff_subset]
        intro q hmem
        rcases (PMF.mem_support_map_iff f (PMF.uniformFintype (Bool × Bool)) q).mp hmem with
          ⟨p, _, rfl⟩
        simp [E₁, f]
      simp [h0]
    rw [hEc, zero_add] at hA
    have hrhs : (2 : ℝ) * (2 : ℝ) ^ (-(2 : ℝ)) = (2 : ℝ) ^ (-(1 : ℝ)) := by norm_num
    exact ⟨A, dec, hrhs ▸ hA⟩
  · let P₂ : PMF ((Fin 2 → Bool) × Bool) := PMF.uniformFintype ((Fin 2 → Bool) × Bool)
    let emb₂ : (Fin 2 → Bool) ↪ (Fin 2 → ZMod 2) :=
      bitVecEmbed 2 (by simp)
    have hbound : ∀ p ∈ (Set.univ : Set ((Fin 2 → Bool) × Bool)),
        (P₂ p).toReal ≤ (4⁻¹ : ℝ) * (P₂.map Prod.snd p.2).toReal := by
      intro p _
      have hP₂ : (P₂ p).toReal = (8⁻¹ : ℝ) := by
        simp [P₂, PMF.uniformFintype_apply]
      have hP₂_snd : (P₂.map Prod.snd p.2).toReal = (2⁻¹ : ℝ) := by
        rw [pmf_map_snd_apply_sum P₂ p.2, ENNReal.toReal_sum fun _ _ ↦ P₂.apply_ne_top _]
        simp [P₂, PMF.uniformFintype_apply]
        norm_num
      rw [hP₂, hP₂_snd]
      norm_num
    have hE_ne : (Set.univ : Set ((Fin 2 → Bool) × Bool)).Nonempty ∧
        ∃ p ∈ (Set.univ : Set ((Fin 2 → Bool) × Bool)), P₂ p ≠ 0 := by
      refine ⟨⟨(fun _ ↦ false, false), trivial⟩, ?_⟩
      obtain ⟨p, hp⟩ := P₂.support_nonempty
      exact ⟨p, trivial, (P₂.mem_support_iff p).mp hp⟩
    have hle : (2 : ℝ) ^ (-(2 : ℝ)) + (4⁻¹ : ℝ) / (1 - (2⁻¹ : ℝ)) ≤ 1 := by norm_num
    obtain ⟨A, hA⟩ := exists_linearHash_condEntropy_ge_of_le_one P₂ emb₂ Set.univ
      (by norm_num : (0 : ℝ) < 4⁻¹) hbound (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num) hE_ne 2 hle
    have hEc : (P₂.toOuterMeasure (Set.univ : Set ((Fin 2 → Bool) × Bool))ᶜ).toReal = 0 := by
      simp
    rw [hEc, zero_div, sub_zero, sub_zero, one_mul] at hA
    have hpos : 0 < -Real.logb 2 ((2 : ℝ) ^ (-(2 : ℝ)) + (4⁻¹ : ℝ) / (1 - (2⁻¹ : ℝ))) := by
      have harg_pos : 0 < (2 : ℝ) ^ (-(2 : ℝ)) + (4⁻¹ : ℝ) / (1 - (2⁻¹ : ℝ)) := by norm_num
      have harg_lt : (2 : ℝ) ^ (-(2 : ℝ)) + (4⁻¹ : ℝ) / (1 - (2⁻¹ : ℝ)) < 1 := by norm_num
      exact neg_pos.mpr (Real.logb_neg (by norm_num) harg_pos harg_lt)
    exact ⟨A, hpos, hA⟩

end LeftoverHashing

end InformationTheory
