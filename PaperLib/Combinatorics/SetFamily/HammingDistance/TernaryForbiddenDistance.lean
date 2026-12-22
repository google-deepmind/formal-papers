module

public import Mathlib.Basic.Real.Basic
public import Mathlib.InformationTheory.Hamming

import PaperLib.Combinatorics.SetFamily.HammingDistance.BinaryForbiddenDistance
import PaperLib.Combinatorics.SetFamily.HammingDistance.DistanceSetBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.EquivFin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Ternary and `q`-ary Forbidden-Distance Exponential Bounds

This module proves exponential upper bounds for subsets of ternary and general `q`-ary (`q ≥ 3`)
Hamming cubes `Fin n → α` avoiding any single linear-regime Hamming distance
`d ∈ [δ n, (1 - δ) n]` (`0 < δ < 1 / 2`), together with the symplectic even-distance bound on
ternary cubes, all under standard Lean axioms.

All public declarations live in `namespace PaperLib.Finset`.

## Main results

* `PaperLib.Finset.card_le_two_pow_of_forall_even_hammingDist`: every subset
  `A ⊆ (Fin k → Fin 3)` whose pairwise Hamming distances are all even satisfies `#A ≤ 2 ^ k`,
  via an isotropic subspace bound in the `2k`-dimensional symplectic space over `ZMod 2`.
* `PaperLib.Finset.exists_exp_bound_ternary_of_forbid_dist`: for every `0 < δ < 1 / 2`, there
  exists `0 < ε < 3` such that for all `n ≥ 1`, all `d ∈ [δ n, (1 - δ) n]`, and every ternary
  code `S ⊆ (Fin n → Fin 3)` avoiding Hamming distance `d`, one has `#S ≤ (3 - ε) ^ n`.
* `PaperLib.Finset.exists_exp_bound_of_forbid_dist`: for every `q ≥ 3` and `0 < δ < 1 / 2`, there
  exists `0 < ε < q` such that for every finite alphabet `α` of cardinality `q`, every `n ≥ 1`,
  every `d ∈ [δ n, (1 - δ) n]`, and every `S ⊆ (Fin n → α)` avoiding Hamming distance `d`, one
  has `#S ≤ (q - ε) ^ n`.

## References

* [F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977](https://doi.org/10.1016/s0924-6509(08)x7030-8)
* [P. Frankl and V. Rödl, *Forbidden Intersections*, Transactions of the American Mathematical
  Society, 1987](https://doi.org/10.1090/s0002-9947-1987-0871675-6)
* [N. Alon and J. H. Spencer, *The Probabilistic Method*, John Wiley & Sons,
  2000](https://doi.org/10.1002/0471722154)
* [P. Keevash, N. Lifshitz, E. Long, and D. Minzer, *Forbidden intersections for codes*,
  Journal of the London Mathematical Society, 2023](https://doi.org/10.1112/jlms.12801)
* Nataly Brukhim, Ariel Bruner, Orit E. Raz, *A note on the distinct distances problem over
  finite fields*, arXiv:2510.10869 (2025) (source licensed under CC BY 4.0).

## Tags

combinatorics, set family, Hamming distance, Frankl–Rödl theorem, forbidden distance, symplectic
-/

public section

open _root_.Finset

namespace PaperLib.Finset

/-! ### Part 1: Symplectic Bound for Even-Distance Ternary Codes -/

private def sympVal : Fin 3 → Fin 2 → ZMod 2
  | 0, 0 => 1
  | 0, 1 => 0
  | 1, 0 => 0
  | 1, 1 => 1
  | 2, 0 => 1
  | 2, 1 => 1

private lemma sympVal_injective : Function.Injective sympVal := by
  intro a b hab
  have h0 : sympVal a 0 = sympVal b 0 := congrFun hab 0
  have h1 : sympVal a 1 = sympVal b 1 := congrFun hab 1
  fin_cases a <;> fin_cases b <;> simp_all [sympVal]

private lemma sympVal_pair (a b : Fin 3) :
    sympVal a 0 * sympVal b 1 + sympVal a 1 * sympVal b 0 = if a = b then 0 else 1 := by
  fin_cases a <;> fin_cases b <;> decide

private def sympForm {k : ℕ} (u w : Fin k × Fin 2 → ZMod 2) : ZMod 2 :=
  ∑ i : Fin k, (u (i, 0) * w (i, 1) + u (i, 1) * w (i, 0))

private def sympEmbed {k : ℕ} (x : Fin k → Fin 3) : Fin k × Fin 2 → ZMod 2 :=
  fun p ↦ sympVal (x p.1) p.2

private lemma sympEmbed_injective {k : ℕ} : Function.Injective (sympEmbed (k := k)) := by
  intro x y hxy
  funext i
  exact sympVal_injective (funext fun b ↦ congrFun hxy (i, b))

private lemma sympForm_sympEmbed {k : ℕ} (x y : Fin k → Fin 3) :
    sympForm (sympEmbed x) (sympEmbed y) = (hammingDist x y : ZMod 2) := by
  rw [sympForm, hammingDist, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [sympEmbed]
  rw [sympVal_pair]
  by_cases h : x i = y i <;> simp [h]

private def sympDual {k : ℕ} (u : Fin k × Fin 2 → ZMod 2) :
    Module.Dual (ZMod 2) (Fin k × Fin 2 → ZMod 2) where
  toFun w := sympForm u w
  map_add' w₁ w₂ := by
    simp only [sympForm, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    ring
  map_smul' c w := by
    simp only [sympForm, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    ring

private def sympLin (k : ℕ) :
    (Fin k × Fin 2 → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) (Fin k × Fin 2 → ZMod 2) where
  toFun := sympDual
  map_add' u₁ u₂ := by
    apply LinearMap.ext; intro w
    change sympForm (u₁ + u₂) w = sympForm u₁ w + sympForm u₂ w
    simp only [sympForm, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  map_smul' c u := by
    apply LinearMap.ext; intro w
    change sympForm (c • u) w = c * sympForm u w
    simp only [sympForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sympLin_injective (k : ℕ) : Function.Injective (sympLin k) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  funext ⟨i, b⟩
  fin_cases b
  · let w : Fin k × Fin 2 → ZMod 2 := fun q ↦ if q = (i, 1) then 1 else 0
    have h0 : sympForm u w = 0 := by simpa [sympLin, sympDual] using congrArg (fun f ↦ f w) hu
    have hsum : sympForm u w = u (i, 0) := by
      rw [sympForm, Finset.sum_eq_single i]
      · simp [w]
      · intro j _ hji; simp [w, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    exact hsum.symm.trans h0
  · let w : Fin k × Fin 2 → ZMod 2 := fun q ↦ if q = (i, 0) then 1 else 0
    have h0 : sympForm u w = 0 := by simpa [sympLin, sympDual] using congrArg (fun f ↦ f w) hu
    have hsum : sympForm u w = u (i, 1) := by
      rw [sympForm, Finset.sum_eq_single i]
      · simp [w]
      · intro j _ hji; simp [w, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    exact hsum.symm.trans h0

/-- Every subset `A ⊆ (Fin k → Fin 3)` whose pairwise Hamming distances are all even has
cardinality at most `2 ^ k`. -/
theorem card_le_two_pow_of_forall_even_hammingDist {k : ℕ} (A : Finset (Fin k → Fin 3))
    (heven : ∀ x ∈ A, ∀ y ∈ A, Even (hammingDist x y)) :
    A.card ≤ 2 ^ k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let V := Fin k × Fin 2 → ZMod 2
  let W : Subspace (ZMod 2) V := Submodule.span (ZMod 2) (sympEmbed '' (A : Set (Fin k → Fin 3)))
  have hmem_ann : ∀ x ∈ A, sympLin k (sympEmbed x) ∈ W.dualAnnihilator := by
    intro x hx
    rw [Submodule.mem_dualAnnihilator]
    have hker : W ≤ LinearMap.ker (sympLin k (sympEmbed x)) := by
      rw [Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change sympForm (sympEmbed x) (sympEmbed y) = 0
      rw [sympForm_sympEmbed, ZMod.natCast_eq_zero_iff]
      exact even_iff_two_dvd.mp (heven x hx y hy)
    exact fun w hw ↦ hker hw
  have hsub : W ≤ W.dualAnnihilator.comap (sympLin k) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact hmem_ann x hx
  let G : W →ₗ[ZMod 2] Module.Dual (ZMod 2) V := (sympLin k).comp W.subtype
  have hGinj : Function.Injective G := (sympLin_injective k).comp Subtype.val_injective
  have hGrange : LinearMap.range G ≤ W.dualAnnihilator := by
    rintro _ ⟨w, rfl⟩; exact hsub w.property
  have hfin_le : Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) W.dualAnnihilator := by
    calc
      Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) (LinearMap.range G) :=
        (LinearEquiv.ofInjective G hGinj).finrank_eq
      _ ≤ Module.finrank (ZMod 2) W.dualAnnihilator := Submodule.finrank_mono hGrange
  have hfin_sum :
      Module.finrank (ZMod 2) W + Module.finrank (ZMod 2) W.dualAnnihilator = 2 * k := by
    rw [Subspace.finrank_add_finrank_dualAnnihilator_eq W, Module.finrank_pi,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hfinW : Module.finrank (ZMod 2) W ≤ k := by omega
  classical
  have hcardW : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  let f : A → W := fun x ↦ ⟨sympEmbed x.val, Submodule.subset_span ⟨x.val, x.property, rfl⟩⟩
  have hfinj : Function.Injective f := fun _ _ hxy ↦
    Subtype.ext (sympEmbed_injective (congrArg Subtype.val hxy))
  have hle : A.card ≤ Fintype.card W := by simpa using Fintype.card_le_of_injective f hfinj
  exact hle.trans (hcardW ▸ Nat.pow_le_pow_right (by norm_num) hfinW)

/-! ### Part 2: Ternary Forbidden-Distance Exponential Bound -/

private def splitCoordEquiv {k m n : ℕ} (hkmn : k + m = n) : Fin k ⊕ Fin m ≃ Fin n :=
  finSumFinEquiv.trans (finCongr hkmn)

private def splitWordEquiv {k m n : ℕ} (hkmn : k + m = n) :
    (Fin n → Fin 3) ≃ (Fin k → Fin 3) × (Fin m → Fin 3) where
  toFun x :=
    (fun i ↦ x (splitCoordEquiv hkmn (Sum.inl i)),
      fun j ↦ x (splitCoordEquiv hkmn (Sum.inr j)))
  invFun p idx := Sum.elim p.1 p.2 ((splitCoordEquiv hkmn).symm idx)
  left_inv x := by
    funext idx
    cases h : (splitCoordEquiv hkmn).symm idx with
    | inl i =>
      have hi : splitCoordEquiv hkmn (Sum.inl i) = idx := by rw [← h, Equiv.apply_symm_apply]
      simp [h, hi]
    | inr j =>
      have hj : splitCoordEquiv hkmn (Sum.inr j) = idx := by rw [← h, Equiv.apply_symm_apply]
      simp [h, hj]
  right_inv p := by ext i <;> simp

private lemma hammingDist_splitWordEquiv_symm {k m n : ℕ} (hkmn : k + m = n)
    (u u' : Fin k → Fin 3) (v v' : Fin m → Fin 3) :
    hammingDist ((splitWordEquiv hkmn).symm (u, v)) ((splitWordEquiv hkmn).symm (u', v')) =
      hammingDist u u' + hammingDist v v' := by
  have h1 :
      hammingDist ((splitWordEquiv hkmn).symm (u, v)) ((splitWordEquiv hkmn).symm (u', v')) =
        (Finset.univ.filter fun s : Fin k ⊕ Fin m ↦ Sum.elim u v s ≠ Sum.elim u' v' s).card := by
    rw [hammingDist]
    symm
    refine Finset.card_equiv (splitCoordEquiv hkmn) fun s ↦ ?_
    rw [Finset.mem_filter, Finset.mem_filter]
    simp [splitWordEquiv]
  rw [h1, hammingDist, hammingDist]
  have hdisj :
      (Finset.univ.filter fun s : Fin k ⊕ Fin m ↦ Sum.elim u v s ≠ Sum.elim u' v' s) =
        (Finset.univ.filter fun i : Fin k ↦ u i ≠ u' i).disjSum
          (Finset.univ.filter fun j : Fin m ↦ v j ≠ v' j) := by
    ext s; cases s <;> simp
  rw [hdisj, Finset.card_disjSum]

private def liftSym (a : Fin 3) (b : ZMod 2) : Fin 3 :=
  if b = 0 then a + 1 else a + 2

private def unliftSym (a c : Fin 3) : ZMod 2 :=
  if c = a + 1 then 0 else 1

private lemma liftSym_ne (a : Fin 3) (b : ZMod 2) : liftSym a b ≠ a := by
  fin_cases a <;> fin_cases b <;> decide

private lemma liftSym_injective (a : Fin 3) : Function.Injective (liftSym a) := by
  intro b₁ b₂ h
  fin_cases a <;> fin_cases b₁ <;> fin_cases b₂ <;> first | rfl | exact absurd h (by decide)

private lemma liftSym_unliftSym {a c : Fin 3} (h : c ≠ a) : liftSym a (unliftSym a c) = c := by
  fin_cases a <;> fin_cases c <;> simp_all [liftSym, unliftSym]

private def liftWord {m : ℕ} (a : Fin m → Fin 3) (w : Fin m → ZMod 2) : Fin m → Fin 3 :=
  fun i ↦ liftSym (a i) (w i)

private lemma liftWord_injective {m : ℕ} (a : Fin m → Fin 3) :
    Function.Injective (liftWord a) :=
  fun _ _ h ↦ funext fun i ↦ liftSym_injective (a i) (congrFun h i)

private lemma hammingDist_liftWord {m : ℕ} (a : Fin m → Fin 3) (w w' : Fin m → ZMod 2) :
    hammingDist (liftWord a w) (liftWord a w') = hammingDist w w' :=
  hammingDist_comp (fun i ↦ liftSym (a i)) (fun i ↦ liftSym_injective (a i))

private lemma zmod_two_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod_two_natCast_sub {a b : ℕ} (hba : b ≤ a) :
    ((a - b : ℕ) : ZMod 2) = (a : ZMod 2) + (b : ZMod 2) := by
  have h1 : ((a - b : ℕ) : ZMod 2) + (b : ZMod 2) = (a : ZMod 2) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hba]
  have hb : (b : ZMod 2) + (b : ZMod 2) = 0 := by
    rcases zmod_two_eq_zero_or_one (b : ZMod 2) with h | h
    · simp [h]
    · rw [h]; decide
  calc
    ((a - b : ℕ) : ZMod 2) = ((a - b : ℕ) : ZMod 2) + ((b : ZMod 2) + (b : ZMod 2)) := by
      rw [hb, add_zero]
    _ = (((a - b : ℕ) : ZMod 2) + (b : ZMod 2)) + (b : ZMod 2) := (add_assoc _ _ _).symm
    _ = (a : ZMod 2) + (b : ZMod 2) := by rw [h1]

private lemma three_pow_sub_pow_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε3 : ε ≤ 3) (n : ℕ) :
    (3 : ℝ) ^ n - (3 - ε) ^ n ≤ ε * (n : ℝ) * (3 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : (3 - ε) ^ n ≤ (3 : ℝ) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    have h2 : ε * (3 - ε) ^ n ≤ ε * (3 : ℝ) ^ n := mul_le_mul_of_nonneg_left hpow hε0
    have h4 : 0 ≤ ε * (3 : ℝ) ^ n := by positivity
    push_cast
    rw [pow_succ, pow_succ]
    linarith

private lemma ternary_slice_bound {k m n d : ℕ} {δ ε₂ : ℝ} (hkmn : k + m = n)
    (hε₂2 : ε₂ < 2)
    (hpair : ∀ (d' : ℕ), (δ / 2) * (m : ℝ) ≤ (d' : ℝ) → (d' : ℝ) ≤ (1 - δ / 2) * (m : ℝ) →
      ∀ (p q : ZMod 2), p + q = (d' : ZMod 2) →
        ∀ 𝒜 ℬ : Finset (Fin m → ZMod 2),
          (∀ x ∈ 𝒜, (hammingNorm x : ZMod 2) = p) →
          (∀ y ∈ ℬ, (hammingNorm y : ZMod 2) = q) →
          (∀ x ∈ 𝒜, ∀ y ∈ ℬ, hammingDist x y ≠ d') →
            ((#𝒜 : ℝ) * (#ℬ : ℝ)) ≤ (2 - ε₂) ^ (2 * m))
    (hk_le_d : k ≤ d)
    (hd_lo : (δ / 2) * (m : ℝ) ≤ (d : ℝ) - (k : ℝ))
    (hd_hi : (d : ℝ) ≤ (1 - δ / 2) * (m : ℝ))
    (S : Finset (Fin n → Fin 3))
    (hS : ∀ x ∈ S, ∀ y ∈ S, hammingDist x y ≠ d)
    (a : Fin m → Fin 3) :
    (#(S.filter fun x ↦ ∀ i : Fin m, (splitWordEquiv hkmn x).2 i ≠ a i) : ℝ) ≤
      2 * (2 : ℝ) ^ n + 2 * (3 : ℝ) ^ k * (2 - ε₂) ^ m := by
  let S_a := S.filter fun x ↦ ∀ i : Fin m, (splitWordEquiv hkmn x).2 i ≠ a i
  let F : (Fin k → Fin 3) × ZMod 2 → Finset (Fin m → ZMod 2) := fun z ↦
    Finset.univ.filter fun w ↦
      (splitWordEquiv hkmn).symm (z.1, liftWord a w) ∈ S ∧ (hammingNorm w : ZMod 2) = z.2
  have hcard_Sa : #S_a = ∑ z : (Fin k → Fin 3) × ZMod 2, #(F z) := by
    rw [← Finset.card_sigma]
    symm
    refine Finset.card_bij
      (fun (q : Σ _ : (Fin k → Fin 3) × ZMod 2, Fin m → ZMod 2) _ ↦
        (splitWordEquiv hkmn).symm (q.1.1, liftWord a q.2)) ?_ ?_ ?_
    · intro ⟨z, w⟩ hq
      rw [Finset.mem_sigma] at hq
      have hfw := (Finset.mem_filter.mp hq.2).2
      refine Finset.mem_filter.mpr ⟨hfw.1, fun i ↦ ?_⟩
      simpa [liftWord] using liftSym_ne (a i) (w i)
    · intro ⟨⟨u₁, p₁⟩, w₁⟩ hq₁ ⟨⟨u₂, p₂⟩, w₂⟩ hq₂ heq
      rw [Finset.mem_sigma] at hq₁ hq₂
      have hfw₁ := (Finset.mem_filter.mp hq₁.2).2
      have hfw₂ := (Finset.mem_filter.mp hq₂.2).2
      dsimp only at hfw₁ hfw₂
      have hp := (splitWordEquiv hkmn).symm.injective heq
      have hu : u₁ = u₂ := congrArg Prod.fst hp
      have hw : w₁ = w₂ := liftWord_injective a (congrArg Prod.snd hp)
      have hp' : p₁ = p₂ := by rw [← hfw₁.2, ← hfw₂.2, hw]
      subst hu; subst hw; subst hp'; rfl
    · intro x hx
      rw [Finset.mem_filter] at hx
      let u := (splitWordEquiv hkmn x).1
      let v := (splitWordEquiv hkmn x).2
      let w : Fin m → ZMod 2 := fun i ↦ unliftSym (a i) (v i)
      have hlift : liftWord a w = v :=
        funext fun i ↦ liftSym_unliftSym (hx.2 i)
      have hsymm : (splitWordEquiv hkmn).symm (u, liftWord a w) = x := by
        rw [hlift]
        exact (splitWordEquiv hkmn).symm_apply_apply x
      refine ⟨⟨(u, (hammingNorm w : ZMod 2)), w⟩, ?_, hsymm⟩
      rw [Finset.mem_sigma]
      exact ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsymm ▸ hx.1, rfl⟩⟩
  let H : Finset ((Fin k → Fin 3) × ZMod 2) :=
    Finset.univ.filter fun z ↦ (2 - ε₂) ^ m < (#(F z) : ℝ)
  have hH_forb : ∀ z₁ ∈ H, ∀ z₂ ∈ H,
      z₁.2 + z₂.2 ≠ ((d - hammingDist z₁.1 z₂.1 : ℕ) : ZMod 2) := by
    intro ⟨u₁, p₁⟩ hz₁ ⟨u₂, p₂⟩ hz₂ hpar
    have hgt₁ : (2 - ε₂) ^ m < (#(F (u₁, p₁)) : ℝ) := (Finset.mem_filter.mp hz₁).2
    have hgt₂ : (2 - ε₂) ^ m < (#(F (u₂, p₂)) : ℝ) := (Finset.mem_filter.mp hz₂).2
    have hu_le_k : hammingDist u₁ u₂ ≤ k := by
      simpa [Fintype.card_fin] using (hammingDist_le_card_fintype (x := u₁) (y := u₂))
    have hu_le_d : hammingDist u₁ u₂ ≤ d := hu_le_k.trans hk_le_d
    set d' : ℕ := d - hammingDist u₁ u₂
    have hd'_lo : (δ / 2) * (m : ℝ) ≤ (d' : ℝ) := by
      have hcast : (d' : ℝ) = (d : ℝ) - (hammingDist u₁ u₂ : ℝ) := Nat.cast_sub hu_le_d
      have huk : (hammingDist u₁ u₂ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hu_le_k
      linarith
    have hd'_hi : (d' : ℝ) ≤ (1 - δ / 2) * (m : ℝ) := by
      have hle : (d' : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d (hammingDist u₁ u₂)
      linarith
    have hforb_w : ∀ w₁ ∈ F (u₁, p₁), ∀ w₂ ∈ F (u₂, p₂), hammingDist w₁ w₂ ≠ d' := by
      intro w₁ hw₁ w₂ hw₂ hdist
      have h1 := (Finset.mem_filter.mp hw₁).2.1
      have h2 := (Finset.mem_filter.mp hw₂).2.1
      have hcomb :
          hammingDist ((splitWordEquiv hkmn).symm (u₁, liftWord a w₁))
            ((splitWordEquiv hkmn).symm (u₂, liftWord a w₂)) = d := by
        rw [hammingDist_splitWordEquiv_symm, hammingDist_liftWord, hdist]
        exact Nat.add_sub_of_le hu_le_d
      exact hS _ h1 _ h2 hcomb
    have hprod := hpair d' hd'_lo hd'_hi p₁ p₂ hpar (F (u₁, p₁)) (F (u₂, p₂))
      (fun w hw ↦ (Finset.mem_filter.mp hw).2.2)
      (fun w hw ↦ (Finset.mem_filter.mp hw).2.2) hforb_w
    have hmul := mul_lt_mul'' hgt₁ hgt₂ (by positivity) (by positivity)
    have hpow : (2 - ε₂) ^ (2 * m) = (2 - ε₂) ^ m * (2 - ε₂) ^ m := by rw [two_mul, pow_add]
    linarith
  have hH_card : #H ≤ 2 * 2 ^ k := by
    rcases zmod_two_eq_zero_or_one (d : ZMod 2) with hd0 | hd1
    · have hHempty : H = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ⟨u, p⟩ hz
        have hneq := hH_forb (u, p) hz (u, p) hz
        have hpp : p + p = 0 := by rcases zmod_two_eq_zero_or_one p with rfl | rfl <;> decide
        simp [hpp, hd0] at hneq
      rw [hHempty, Finset.card_empty]
      exact Nat.zero_le _
    · let H₀ := (Finset.univ : Finset (Fin k → Fin 3)).filter fun u ↦ (u, (0 : ZMod 2)) ∈ H
      let H₁ := (Finset.univ : Finset (Fin k → Fin 3)).filter fun u ↦ (u, (1 : ZMod 2)) ∈ H
      have hslice_even : ∀ (p : ZMod 2) (u₁ u₂ : Fin k → Fin 3),
          (u₁, p) ∈ H → (u₂, p) ∈ H → Even (hammingDist u₁ u₂) := by
        intro p u₁ u₂ h1 h2
        have hneq := hH_forb (u₁, p) h1 (u₂, p) h2
        have hu_le_k : hammingDist u₁ u₂ ≤ k := by
          simpa [Fintype.card_fin] using (hammingDist_le_card_fintype (x := u₁) (y := u₂))
        have hu_le_d : hammingDist u₁ u₂ ≤ d := hu_le_k.trans hk_le_d
        have hpp : p + p = 0 := by rcases zmod_two_eq_zero_or_one p with rfl | rfl <;> decide
        rw [hpp, zmod_two_natCast_sub hu_le_d, hd1] at hneq
        have hzero : (hammingDist u₁ u₂ : ZMod 2) = 0 := by
          rcases zmod_two_eq_zero_or_one (hammingDist u₁ u₂ : ZMod 2) with h | h
          · exact h
          · exfalso; apply hneq; rw [h]; decide
        exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
      have hH₀ : #H₀ ≤ 2 ^ k := card_le_two_pow_of_forall_even_hammingDist H₀ fun u₁ h1 u₂ h2 ↦
        hslice_even 0 u₁ u₂ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hH₁ : #H₁ ≤ 2 ^ k := card_le_two_pow_of_forall_even_hammingDist H₁ fun u₁ h1 u₂ h2 ↦
        hslice_even 1 u₁ u₂ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hH_split : #H = #H₀ + #H₁ := by
        have hsub0 : H = H₀.image (fun u ↦ (u, (0 : ZMod 2))) ∪
            H₁.image (fun u ↦ (u, (1 : ZMod 2))) := by
          ext ⟨u, p⟩
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, Prod.mk.injEq, H₀, H₁]
          constructor
          · intro hp
            rcases zmod_two_eq_zero_or_one p with rfl | rfl
            · exact Or.inl ⟨u, hp, rfl, rfl⟩
            · exact Or.inr ⟨u, hp, rfl, rfl⟩
          · rintro (⟨u', hu', rfl, rfl⟩ | ⟨u', hu', rfl, rfl⟩) <;> exact hu'
        have hdisj : Disjoint (H₀.image (fun u ↦ (u, (0 : ZMod 2))))
            (H₁.image (fun u ↦ (u, (1 : ZMod 2)))) := by
          rw [Finset.disjoint_left]
          intro z h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
          exact zero_ne_one (congrArg Prod.snd h).symm
        rw [hsub0, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h),
          Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h)]
      omega
  have hsum_split :
      (#S_a : ℝ) = (∑ z ∈ H, (#(F z) : ℝ)) + (∑ z ∈ Hᶜ, (#(F z) : ℝ)) := by
    have hcast : (#S_a : ℝ) = ∑ z : (Fin k → Fin 3) × ZMod 2, (#(F z) : ℝ) := by
      exact_mod_cast hcard_Sa
    rw [hcast, ← Finset.sum_add_sum_compl H (fun z ↦ (#(F z) : ℝ))]
  have hheavy : ∑ z ∈ H, (#(F z) : ℝ) ≤ 2 * (2 : ℝ) ^ n := by
    have hterm : ∀ z ∈ H, (#(F z) : ℝ) ≤ (2 : ℝ) ^ m := by
      intro z _
      have hle : #(F z) ≤ 2 ^ m :=
        (Finset.card_le_univ (F z)).trans_eq (by simp [Fintype.card_pi, ZMod.card])
      exact_mod_cast hle
    have hH_r : (#H : ℝ) ≤ 2 * (2 : ℝ) ^ k := by exact_mod_cast hH_card
    calc
      ∑ z ∈ H, (#(F z) : ℝ) ≤ ∑ _z ∈ H, (2 : ℝ) ^ m := Finset.sum_le_sum hterm
      _ = (#H : ℝ) * (2 : ℝ) ^ m := by simp
      _ ≤ (2 * (2 : ℝ) ^ k) * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_right hH_r (by positivity)
      _ = 2 * (2 : ℝ) ^ n := by rw [mul_assoc, ← pow_add, hkmn]
  have hlight : ∑ z ∈ Hᶜ, (#(F z) : ℝ) ≤ 2 * (3 : ℝ) ^ k * (2 - ε₂) ^ m := by
    have hterm : ∀ z ∈ Hᶜ, (#(F z) : ℝ) ≤ (2 - ε₂) ^ m := by
      intro z hz
      rw [Finset.mem_compl] at hz
      have hnot : ¬ (2 - ε₂) ^ m < (#(F z) : ℝ) := fun h ↦
        hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact le_of_not_gt hnot
    have hHc : (#(Hᶜ) : ℝ) ≤ 2 * (3 : ℝ) ^ k := by
      have hle : #(Hᶜ) ≤ 2 * 3 ^ k :=
        (Finset.card_le_univ (Hᶜ)).trans_eq
          (by simp [Fintype.card_prod, Fintype.card_pi, ZMod.card, mul_comm])
      exact_mod_cast hle
    calc
      ∑ z ∈ Hᶜ, (#(F z) : ℝ) ≤ ∑ _z ∈ Hᶜ, (2 - ε₂) ^ m := Finset.sum_le_sum hterm
      _ = (#(Hᶜ) : ℝ) * (2 - ε₂) ^ m := by simp
      _ ≤ (2 * (3 : ℝ) ^ k) * (2 - ε₂) ^ m :=
        mul_le_mul_of_nonneg_right hHc (pow_nonneg (by linarith) m)
  rw [hsum_split]
  linarith

private lemma ternary_double_count {k m n : ℕ} (hkmn : k + m = n) (S : Finset (Fin n → Fin 3)) :
    2 ^ m * #S =
      ∑ a : Fin m → Fin 3, #(S.filter fun x ↦ ∀ i : Fin m, (splitWordEquiv hkmn x).2 i ≠ a i) := by
  have hswap :
      ∑ a : Fin m → Fin 3,
          #(S.filter fun x ↦ ∀ i : Fin m, (splitWordEquiv hkmn x).2 i ≠ a i) =
        ∑ x ∈ S, #(Finset.univ.filter fun a : Fin m → Fin 3 ↦
          ∀ i : Fin m, (splitWordEquiv hkmn x).2 i ≠ a i) := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  have hconst :
      ∀ x ∈ S, #(Finset.univ.filter fun a : Fin m → Fin 3 ↦
          ∀ i : Fin m, (splitWordEquiv hkmn x).2 i ≠ a i) = 2 ^ m := by
    intro x _
    have heq :
        (Finset.univ.filter fun a : Fin m → Fin 3 ↦
            ∀ i : Fin m, (splitWordEquiv hkmn x).2 i ≠ a i) =
          Fintype.piFinset fun i : Fin m ↦ (Finset.univ : Finset (Fin 3)).erase
            ((splitWordEquiv hkmn x).2 i) := by
      ext a
      simp [Fintype.mem_piFinset, ne_comm]
    rw [heq, Fintype.card_piFinset]
    have hprod :
        ∏ i : Fin m, ((Finset.univ : Finset (Fin 3)).erase ((splitWordEquiv hkmn x).2 i)).card =
          ∏ _ : Fin m, 2 := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Exponential upper bound for ternary codes avoiding a linear-regime Hamming distance: for every
`0 < δ < 1 / 2`, there exists `0 < ε < 3` such that for every `n ≥ 1`, every
`d ∈ [δ n, (1 - δ) n]`, and every `S ⊆ (Fin n → Fin 3)` with no pair at Hamming distance `d`,
one has `#S ≤ (3 - ε) ^ n`. -/
theorem exists_exp_bound_ternary_of_forbid_dist {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 3 ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (d : ℕ),
        δ * (n : ℝ) ≤ (d : ℝ) → (d : ℝ) ≤ (1 - δ) * (n : ℝ) →
          ∀ S : Finset (Fin n → Fin 3),
            (∀ x ∈ S, ∀ y ∈ S, hammingDist x y ≠ d) →
              (#S : ℝ) ≤ (3 - ε) ^ n := by
  obtain ⟨ε₂, M₀, hε₂0, hε₂2, hpair⟩ :=
    exists_exp_bound_binary_pair_same_parity (δ := δ / 2) (by linarith) (by linarith)
  let r₁ : ℝ := (2 / 3 : ℝ) ^ (δ / 8)
  let r₂ : ℝ := (1 - ε₂ / 2) ^ (3 / 4 : ℝ)
  let r : ℝ := max r₁ r₂
  have hr₁0 : 0 < r₁ := Real.rpow_pos_of_pos (by norm_num) _
  have hr₁1 : r₁ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hr₂0 : 0 < r₂ := Real.rpow_pos_of_pos (by linarith) _
  have hr₂1 : r₂ < 1 := Real.rpow_lt_one (by linarith) (by linarith) (by norm_num)
  have hr0 : 0 < r := lt_of_lt_of_le hr₁0 (le_max_left _ _)
  have hr1 : r < 1 := max_lt hr₁1 hr₂1
  let r' : ℝ := (1 + r) / 2
  have hrr' : r < r' := by dsimp only [r']; linarith
  let t : ℝ := r' / r - 1
  have ht0 : 0 < t := by
    have : 1 < r' / r := (one_lt_div hr0).mpr hrr'
    dsimp only [t]
    linarith
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (8 / δ)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (3 / t)
  let N₀ : ℕ := max (max (2 * M₀) N₁) N₂
  let ε : ℝ := min (3 * (1 - r) / 2) (1 / (((N₀ : ℝ) + 1) * (3 : ℝ) ^ N₀))
  have hε0 : 0 < ε := lt_min (by linarith) (by positivity)
  have hε_le1 : ε ≤ 3 * (1 - r) / 2 := min_le_left _ _
  have hε_le2 : ε ≤ 1 / (((N₀ : ℝ) + 1) * (3 : ℝ) ^ N₀) := min_le_right _ _
  have hε3 : ε < 3 := lt_of_le_of_lt hε_le1 (by linarith)
  refine ⟨ε, hε0, hε3, fun n hn d hd_lo hd_hi S hS ↦ ?_⟩
  by_cases hN : N₀ ≤ n
  · let k : ℕ := ⌊(δ / 4) * (n : ℝ)⌋₊
    have hk_le_real : (k : ℝ) ≤ (δ / 4) * (n : ℝ) := Nat.floor_le (by positivity)
    have hk_lt_real : (δ / 4) * (n : ℝ) - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
    have hn_N₁ : 8 / δ < (n : ℝ) := by
      have h1 : N₁ ≤ n := (le_max_right (2 * M₀) N₁).trans ((le_max_left _ N₂).trans hN)
      exact lt_of_lt_of_le hN₁ (by exact_mod_cast h1)
    have hk_ge_real : (δ / 8) * (n : ℝ) ≤ (k : ℝ) := by
      have h8 : 8 < (n : ℝ) * δ := (div_lt_iff₀ hδ0).mp hn_N₁
      linarith
    have hk_le_n : k ≤ n := by
      have : (k : ℝ) ≤ (n : ℝ) := by nlinarith
      exact_mod_cast this
    let m : ℕ := n - k
    have hkmn : k + m = n := Nat.add_sub_of_le hk_le_n
    have hm_cast : (m : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk_le_n
    have hm_ge : (3 / 4 : ℝ) * (n : ℝ) ≤ (m : ℝ) := by nlinarith
    have hm_ge_M₀ : M₀ ≤ m := by
      have hn_M₀ : (2 * M₀ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_max_left (2 * M₀) N₁).trans ((le_max_left _ N₂).trans hN)
      have : (M₀ : ℝ) ≤ (m : ℝ) := by linarith
      exact_mod_cast this
    have hk_le_d : k ≤ d := by
      have : (k : ℝ) ≤ (d : ℝ) := by nlinarith
      exact_mod_cast this
    have hd_lo' : (δ / 2) * (m : ℝ) ≤ (d : ℝ) - (k : ℝ) := by nlinarith
    have hd_hi' : (d : ℝ) ≤ (1 - δ / 2) * (m : ℝ) := by nlinarith
    have hslice := fun a : Fin m → Fin 3 ↦
      ternary_slice_bound hkmn hε₂2 (hpair m hm_ge_M₀) hk_le_d hd_lo' hd_hi' S hS a
    have hdc_real :
        (2 : ℝ) ^ m * (#S : ℝ) =
          ∑ a : Fin m → Fin 3,
            (#(S.filter fun x ↦ ∀ i : Fin m, (splitWordEquiv hkmn x).2 i ≠ a i) : ℝ) := by
      exact_mod_cast ternary_double_count hkmn S
    have hsum_le :
        (2 : ℝ) ^ m * (#S : ℝ) ≤
          (3 : ℝ) ^ m * (2 * (2 : ℝ) ^ n + 2 * (3 : ℝ) ^ k * (2 - ε₂) ^ m) := by
      rw [hdc_real]
      calc
        ∑ a : Fin m → Fin 3,
            (#(S.filter fun x ↦ ∀ i : Fin m, (splitWordEquiv hkmn x).2 i ≠ a i) : ℝ)
            ≤ ∑ _a : Fin m → Fin 3, (2 * (2 : ℝ) ^ n + 2 * (3 : ℝ) ^ k * (2 - ε₂) ^ m) :=
          Finset.sum_le_sum fun a _ ↦ hslice a
        _ = (3 : ℝ) ^ m * (2 * (2 : ℝ) ^ n + 2 * (3 : ℝ) ^ k * (2 - ε₂) ^ m) := by
          simp [Fintype.card_pi]; ring
    have hS_div :
        (#S : ℝ) ≤ 2 * (3 : ℝ) ^ n * ((2 / 3 : ℝ) ^ k + (1 - ε₂ / 2) ^ m) := by
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      refine le_of_mul_le_mul_left ?_ h2m_pos
      refine hsum_le.trans_eq ?_
      have hpow2 : (2 : ℝ) ^ n = (2 : ℝ) ^ k * (2 : ℝ) ^ m := by rw [← hkmn, pow_add]
      have hpow3 : (3 : ℝ) ^ n = (3 : ℝ) ^ k * (3 : ℝ) ^ m := by rw [← hkmn, pow_add]
      have hterm1 :
          (3 : ℝ) ^ m * (2 * (2 : ℝ) ^ n) =
            (2 : ℝ) ^ m * (2 * (3 : ℝ) ^ n * (2 / 3 : ℝ) ^ k) := by
        rw [hpow2, hpow3, div_pow]
        field_simp
      have hterm2 :
          (3 : ℝ) ^ m * (2 * (3 : ℝ) ^ k * (2 - ε₂) ^ m) =
            (2 : ℝ) ^ m * (2 * (3 : ℝ) ^ n * (1 - ε₂ / 2) ^ m) := by
        have h1 : (2 : ℝ) * (1 - ε₂ / 2) = 2 - ε₂ := by ring
        rw [hpow3]
        calc
          (3 : ℝ) ^ m * (2 * (3 : ℝ) ^ k * (2 - ε₂) ^ m)
              = 2 * ((3 : ℝ) ^ k * (3 : ℝ) ^ m) * ((2 : ℝ) * (1 - ε₂ / 2)) ^ m := by
            rw [h1]; ring
          _ = (2 : ℝ) ^ m * (2 * ((3 : ℝ) ^ k * (3 : ℝ) ^ m) * (1 - ε₂ / 2) ^ m) := by
            rw [mul_pow]; ring
      linarith
    have hpow_r1 : (2 / 3 : ℝ) ^ k ≤ r ^ n := by
      calc
        (2 / 3 : ℝ) ^ k = (2 / 3 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (2 / 3 : ℝ) ^ ((δ / 8) * (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hk_ge_real
        _ = r₁ ^ n := by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
        _ ≤ r ^ n := pow_le_pow_left₀ hr₁0.le (le_max_left _ _) n
    have hpow_r2 : (1 - ε₂ / 2) ^ m ≤ r ^ n := by
      calc
        (1 - ε₂ / 2) ^ m = (1 - ε₂ / 2) ^ (m : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (1 - ε₂ / 2) ^ ((3 / 4 : ℝ) * (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) hm_ge
        _ = r₂ ^ n := by rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
        _ ≤ r ^ n := pow_le_pow_left₀ hr₂0.le (le_max_right _ _) n
    have h4_le : (4 : ℝ) ≤ (r' / r) ^ n := by
      rw [show r' / r = 1 + t by dsimp only [t]; ring]
      have hn_N₂ : 3 / t < (n : ℝ) :=
        lt_of_lt_of_le hN₂ (by exact_mod_cast (le_max_right _ N₂).trans hN)
      have hnt : 3 < (n : ℝ) * t := (div_lt_iff₀ ht0).mp hn_N₂
      have hbern : 1 + (n : ℝ) * t ≤ (1 + t) ^ n := by
        simpa [add_comm] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ t) n
      linarith
    have h4r : 4 * r ^ n ≤ r' ^ n := by
      rw [show r' ^ n = (r' / r) ^ n * r ^ n by rw [← mul_pow]; congr 1; field_simp]
      exact mul_le_mul_of_nonneg_right h4_le (pow_nonneg hr0.le n)
    have h3r' : 3 * r' ≤ 3 - ε := by
      dsimp only [r']
      linarith
    calc
      (#S : ℝ) ≤ 2 * (3 : ℝ) ^ n * ((2 / 3 : ℝ) ^ k + (1 - ε₂ / 2) ^ m) := hS_div
      _ ≤ 2 * (3 : ℝ) ^ n * (r ^ n + r ^ n) := by
        exact mul_le_mul_of_nonneg_left (add_le_add hpow_r1 hpow_r2) (by positivity)
      _ = (3 : ℝ) ^ n * (4 * r ^ n) := by ring
      _ ≤ (3 : ℝ) ^ n * r' ^ n := mul_le_mul_of_nonneg_left h4r (by positivity)
      _ = (3 * r') ^ n := (mul_pow 3 r' n).symm
      _ ≤ (3 - ε) ^ n := pow_le_pow_left₀ (by linarith) h3r' n
  · have hlt : n < N₀ := not_le.mp hN
    have hd_le_n : d ≤ n := by exact_mod_cast (by nlinarith : (d : ℝ) ≤ (n : ℝ))
    let y : Fin n → Fin 3 := fun i ↦ if i.val < d then 1 else 0
    have hdist : hammingDist (0 : Fin n → Fin 3) y = d := by
      rw [hammingDist]
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ (0 : Fin n → Fin 3) i ≠ y i) =
          Finset.univ.image (Fin.castLE hd_le_n) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply,
          Finset.mem_image, y]
        constructor
        · intro h
          have hi : i.val < d := by by_contra hnot; simp [hnot] at h
          exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        · rintro ⟨j, rfl⟩
          simp [j.isLt]
      rw [hfilt, Finset.card_image_of_injective _ (Fin.castLE_injective hd_le_n),
        Finset.card_univ, Fintype.card_fin]
    have hS_lt : #S < 3 ^ n := by
      rw [← show #(Finset.univ : Finset (Fin n → Fin 3)) = 3 ^ n by
        simp [Fintype.card_pi]]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩)
      intro heq
      exact hS 0 (heq ▸ Finset.mem_univ 0) y (heq ▸ Finset.mem_univ y) hdist
    have hS_le : (#S : ℝ) ≤ (3 : ℝ) ^ n - 1 := by
      have : (#S : ℝ) + 1 ≤ (3 : ℝ) ^ n := by exact_mod_cast hS_lt
      linarith
    have hdiff := three_pow_sub_pow_le hε0.le hε3.le n
    have hsmall : ε * (n : ℝ) * (3 : ℝ) ^ n ≤ 1 := by
      have hn_le : (n : ℝ) ≤ (N₀ : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ N₀ + 1)
      have hpow_le : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ N₀ := pow_le_pow_right₀ (by norm_num) hlt.le
      calc
        ε * (n : ℝ) * (3 : ℝ) ^ n
            ≤ (1 / (((N₀ : ℝ) + 1) * (3 : ℝ) ^ N₀)) * (((N₀ : ℝ) + 1) * (3 : ℝ) ^ N₀) := by
          rw [mul_assoc]
          exact mul_le_mul hε_le2 (mul_le_mul hn_le hpow_le (by positivity) (by positivity))
            (by positivity) (by positivity)
        _ = 1 := by field_simp
    linarith

/-! ### Part 3: General `q`-ary Forbidden-Distance Exponential Bound -/

/-- General `q`-ary (`q ≥ 3`) forbidden-distance exponential bound: for every `q ≥ 3` and
`0 < δ < 1 / 2`, there exists `0 < ε < q` such that for every finite alphabet `α` of size `q`,
every `n ≥ 1`, every `d ∈ [δ n, (1 - δ) n]`, and every subset `S ⊆ (Fin n → α)` with no pair at
Hamming distance `d`, one has `#S ≤ (q - ε) ^ n`. -/
theorem exists_exp_bound_of_forbid_dist {q : ℕ} (hq : 3 ≤ q) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < 1 / 2) :
    ∃ ε : ℝ, 0 < ε ∧ ε < (q : ℝ) ∧
      ∀ (α : Type*) [Fintype α] [DecidableEq α], Fintype.card α = q →
        ∀ (n : ℕ), 1 ≤ n → ∀ (d : ℕ),
          δ * (n : ℝ) ≤ (d : ℝ) → (d : ℝ) ≤ (1 - δ) * (n : ℝ) →
            ∀ S : Finset (Fin n → α),
              (∀ x ∈ S, ∀ y ∈ S, hammingDist x y ≠ d) →
                (#S : ℝ) ≤ ((q : ℝ) - ε) ^ n := by
  obtain ⟨ε₃, hε₃0, hε₃3, htern⟩ := exists_exp_bound_ternary_of_forbid_dist hδ0 hδ
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  let ε : ℝ := (q : ℝ) * ε₃ / 3
  have hε0 : 0 < ε := by dsimp only [ε]; positivity
  have hεq : ε < (q : ℝ) := by dsimp only [ε]; nlinarith
  refine ⟨ε, hε0, hεq, fun α _ _ hcard n hn d hd_lo hd_hi S hS ↦ ?_⟩
  have hsubcube :
      ∀ T : Fin n → Finset α, (∀ i, (T i).card = 3) →
        ((S.filter fun x ↦ ∀ i, x i ∈ T i).card : ℝ) ≤ (3 - ε₃) ^ n := by
    intro T hT
    let e : ∀ i : Fin n, Fin 3 ≃ T i := fun i ↦ (Finset.equivFinOfCardEq (hT i)).symm
    let φ : (Fin n → Fin 3) → (Fin n → α) := fun w i ↦ (e i (w i)).val
    have hφ_inj : Function.Injective φ := fun w₁ w₂ h ↦
      funext fun i ↦ (e i).injective (Subtype.ext (congrFun h i))
    have hφ_dist : ∀ w₁ w₂, hammingDist (φ w₁) (φ w₂) = hammingDist w₁ w₂ := fun w₁ w₂ ↦
      hammingDist_comp (fun i b ↦ (e i b).val) fun i _ _ h ↦ (e i).injective (Subtype.ext h)
    let S_T : Finset (Fin n → Fin 3) := Finset.univ.filter fun w ↦ φ w ∈ S
    have hcard_eq : (S.filter fun x ↦ ∀ i, x i ∈ T i).card = S_T.card := by
      rw [← Finset.card_image_of_injective S_T hφ_inj]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, S_T]
      constructor
      · rintro ⟨hxS, hxT⟩
        refine ⟨fun i ↦ (e i).symm ⟨x i, hxT i⟩, ?_, ?_⟩
        · have hfx : φ (fun i ↦ (e i).symm ⟨x i, hxT i⟩) = x := by
            funext i; simp [φ]
          rwa [hfx]
        · funext i; simp [φ]
      · rintro ⟨w, hwS, rfl⟩
        exact ⟨hwS, fun i ↦ (e i (w i)).property⟩
    rw [hcard_eq]
    exact htern n hn d hd_lo hd_hi S_T fun w₁ hw₁ w₂ hw₂ hdist ↦
      hS (φ w₁) (Finset.mem_filter.mp hw₁).2 (φ w₂) (Finset.mem_filter.mp hw₂).2
        (by rw [hφ_dist, hdist])
  have havg := card_le_of_forall_powersetCard_pi_le (r := 3) (by norm_num) (by omega) S hsubcube
  rw [hcard] at havg
  calc
    (#S : ℝ) ≤ ((q : ℝ) / 3) ^ n * (3 - ε₃) ^ n := havg
    _ = (((q : ℝ) / 3) * (3 - ε₃)) ^ n := (mul_pow _ _ n).symm
    _ = ((q : ℝ) - ε) ^ n := by congr 1; dsimp only [ε]; ring

end PaperLib.Finset
