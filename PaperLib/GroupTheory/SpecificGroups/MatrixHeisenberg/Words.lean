/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.SpecificGroups.MatrixHeisenberg.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import TauCeti.GroupTheory.FreeGroup.Abelianization.Basic
import TauCeti.GroupTheory.FreeGroup.Nielsen.Basic

/-!
# Nielsen Normal Form, Free Two-Step Nilpotent Quotient, and Integral Verbal Closure

This module establishes the integer-coefficient verbal closure machinery for the rank-$1$
Heisenberg group `TauCeti.HeisenbergGroup ℤ` alongside the supporting free-group and nilpotent
quotient theorems:

1. **Nielsen reduction (`FreeGroup.nielsen_normalForm_first_gen`,
   `FreeGroup.range_evalWord_eq_of_mulEquiv`)**: using `TauCeti.FreeGroup.nielsenMul` and
   `TauCeti.FreeGroup.generatorInversion`, any word $w \in F_{s+1}$ can be transformed by an
   automorphism $e \in \mathrm{Aut}(F_{s+1})$ into $x_0^m w'$ with $m \in \mathbb{N}$ and
   $w' \in [F_{s+1}, F_{s+1}]$, without changing its word-evaluation image in any group.
2. **Free two-step nilpotent group (`FreeGroup.freeNilpotentClassTwoHeisenbergEquiv`)**:
   explicit isomorphism $F_2 / \gamma_2(F_2) \simeq* \mathbb{H}(\mathbb{Z})$ proved via the
   normal form $(x, y, z) \leftrightarrow \bar{b}^y \bar{a}^x [\bar{a}, \bar{b}]^z$.
3. **Alternating bilinear commutator evaluation and verbal commutator closure
   (`FreeGroup.evalWord_commutator_heisenberg_eq_bilinear`,
   `FreeGroup.mul_mem_range_evalWord_heisenberg_of_mem_commutator`)**: every commutator word
   $w' \in [F_s, F_s]$ evaluates on $\mathbb{H}(R)$ to an integral alternating bilinear form in
   $(x_i, y_j)$, and over $\mathbb{Z}$ every word image $w(\mathbb{H}(\mathbb{Z}))$ is closed
   under multiplication by elements in $w(\mathbb{H}(\mathbb{Z})) \cap [\mathbb{H}(\mathbb{Z}),
   \mathbb{H}(\mathbb{Z})]$.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `FreeGroup.freeNilpotentClassTwoHeisenbergEquiv`: explicit isomorphism from
  `FreeGroup (Fin 2) ⧸ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2` to
  `TauCeti.HeisenbergGroup ℤ`.

## Main results

* `FreeGroup.nielsen_normalForm_first_gen`, `FreeGroup.range_evalWord_eq_of_mulEquiv`: Nielsen
  normal form for the first generator and invariance of word ranges under free-group isomorphisms.
* `FreeGroup.freeNilpotentClassTwoHeisenbergEquiv_mk_zero`,
  `FreeGroup.freeNilpotentClassTwoHeisenbergEquiv_mk_one`,
  `FreeGroup.freeNilpotentClassTwoHeisenbergEquiv_symm_apply`: generator and inverse evaluation
  lemmas for the free two-step nilpotent quotient isomorphism.
* `FreeGroup.evalWord_commutator_heisenberg_eq_bilinear`: evaluation of commutator words on
  `TauCeti.HeisenbergGroup R` as alternating integral bilinear forms.
* `FreeGroup.mul_mem_range_evalWord_heisenberg_of_mem_commutator`: verbal commutator closure in
  `TauCeti.HeisenbergGroup ℤ`.

## References

* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Springer, 1977 (Nielsen
  transformations on free groups).
* M. Hall, *The Theory of Groups*, Macmillan, 1959 (free nilpotent groups and commutator calculus).
* Filipp D. Denissov, *Finite normal subgroups of strongly verbally closed groups*,
  arXiv:2301.02752 (2023) (source licensed under CC BY 4.0).

## Tags

free group, Nielsen transformation, Heisenberg group, nilpotent group, verbal subgroup
-/

public section

open Subgroup
open TauCeti (HeisenbergGroup)
open Group (MatrixHeisenbergGroup)
open scoped commutatorElement

namespace FreeGroup

section NielsenNormalForm

private def expCoord {α : Type*} [DecidableEq α] (w : FreeGroup α) (i : α) : ℤ :=
  Multiplicative.toAdd (FreeGroup.expSum w) i

private lemma expCoord_one {α : Type*} [DecidableEq α] (i : α) :
    expCoord (1 : FreeGroup α) i = 0 := by
  simp [expCoord]

private lemma expCoord_of {α : Type*} [DecidableEq α] (a i : α) :
    expCoord (FreeGroup.of a) i = if a = i then 1 else 0 := by
  simp [expCoord, FreeGroup.expSum_of, Pi.single_apply, eq_comm]

private lemma expCoord_inv {α : Type*} [DecidableEq α] (w : FreeGroup α) (i : α) :
    expCoord w⁻¹ i = -expCoord w i := by
  simp [expCoord]

private lemma expCoord_mul {α : Type*} [DecidableEq α] (u v : FreeGroup α) (i : α) :
    expCoord (u * v) i = expCoord u i + expCoord v i := by
  simp [expCoord]

private lemma expCoord_pow {α : Type*} [DecidableEq α] (w : FreeGroup α) (n : ℕ) (i : α) :
    expCoord (w ^ n) i = (n : ℤ) * expCoord w i := by
  simp [expCoord]

private lemma expCoord_zpow {α : Type*} [DecidableEq α] (w : FreeGroup α) (k : ℤ) (i : α) :
    expCoord (w ^ k) i = k * expCoord w i := by
  simp [expCoord]

private lemma expCoord_generatorInversion {α : Type*} [DecidableEq α]
    (w : FreeGroup α) (i : α) :
    expCoord (TauCeti.FreeGroup.generatorInversion w) i = -expCoord w i := by
  induction w using FreeGroup.induction_on with
  | one => simp [expCoord_one]
  | of a => rw [TauCeti.FreeGroup.generatorInversion_of, expCoord_inv]
  | inv_of a ih => rw [MulEquiv.map_inv, expCoord_inv, expCoord_inv, ih]
  | mul u v hu hv =>
    rw [MulEquiv.map_mul, expCoord_mul, expCoord_mul, hu, hv]
    omega

private lemma expCoord_nielsenMul {α : Type*} [DecidableEq α]
    (a b : α) (hab : a ≠ b) (k : ℤ) (w : FreeGroup α) (i : α) :
    expCoord (TauCeti.FreeGroup.nielsenMul a b hab k w) i =
      if i = b then expCoord w b + k * expCoord w a else expCoord w i := by
  induction w using FreeGroup.induction_on with
  | one => simp [expCoord_one]
  | of c =>
    by_cases hca : c = a
    · subst hca
      rw [TauCeti.FreeGroup.nielsenMul_of_left]
      simp only [expCoord_mul, expCoord_zpow, expCoord_of]
      by_cases hib : i = b
      · subst hib
        simp [hab]
      · simp [hib, Ne.symm hib]
    · rw [TauCeti.FreeGroup.nielsenMul_of_ne a b c hab k hca]
      simp only [expCoord_of]
      by_cases hib : i = b
      · subst hib
        simp [hca]
      · simp [hib]
  | inv_of c hc =>
    simp only [MulEquiv.map_inv, expCoord_inv, hc]
    split_ifs <;> ring
  | mul u v hu hv =>
    simp only [MulEquiv.map_mul, expCoord_mul, hu, hv]
    split_ifs <;> ring

private lemma nielsen_step_bound {s : ℕ} {a b : Fin (s + 1)} (hab : a ≠ b)
    (w : FreeGroup (Fin (s + 1))) (ha0 : expCoord w a ≠ 0)
    (hle : (expCoord w a).natAbs ≤ (expCoord w b).natAbs) :
    let e₁ := TauCeti.FreeGroup.nielsenMul a b hab (-(expCoord w b / expCoord w a))
    expCoord (e₁ w) a = expCoord w a ∧
      (expCoord (e₁ w) b).natAbs < (expCoord w b).natAbs := by
  intro e₁
  have ha' : expCoord (e₁ w) a = expCoord w a := by
    rw [expCoord_nielsenMul]; simp [hab]
  have hb' : expCoord (e₁ w) b = expCoord w b % expCoord w a := by
    rw [expCoord_nielsenMul]; simp only [↓reduceIte]
    linarith [Int.emod_add_mul_ediv (expCoord w b) (expCoord w a)]
  have hmod_nonneg : 0 ≤ expCoord w b % expCoord w a := Int.emod_nonneg _ ha0
  have hmod_lt : expCoord w b % expCoord w a < |expCoord w a| := Int.emod_lt_abs _ ha0
  refine ⟨ha', ?_⟩
  exact Int.ofNat_lt.mp (by
    rw [hb', Int.natCast_natAbs, abs_of_nonneg hmod_nonneg]
    exact lt_of_lt_of_le hmod_lt (by rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr hle))

private lemma nielsen_clear_pair {s : ℕ} (a b : Fin (s + 1)) (hab : a ≠ b) :
    ∀ (N : ℕ) (w : FreeGroup (Fin (s + 1))),
      (expCoord w a).natAbs + (expCoord w b).natAbs ≤ N →
      ∃ e : FreeGroup (Fin (s + 1)) ≃* FreeGroup (Fin (s + 1)),
        expCoord (e w) b = 0 ∧ ∀ c, c ≠ a → c ≠ b → expCoord (e w) c = expCoord w c
  | 0, w, hN => ⟨MulEquiv.refl _, by rw [MulEquiv.refl_apply]; omega, fun _ _ _ ↦ rfl⟩
  | N + 1, w, hN => by
    by_cases hb0 : expCoord w b = 0
    · exact ⟨MulEquiv.refl _, hb0, fun _ _ _ ↦ rfl⟩
    · by_cases ha0 : expCoord w a = 0
      · let e₀ := (TauCeti.FreeGroup.nielsenMul a b hab 1).trans
          ((TauCeti.FreeGroup.nielsenMul b a hab.symm (-1)).trans
            (TauCeti.FreeGroup.nielsenMul a b hab 1))
        exact ⟨e₀, by simp [e₀, expCoord_nielsenMul, hab, hab.symm, ha0],
          fun c hca hcb ↦ by simp [e₀, expCoord_nielsenMul, hca, hcb]⟩
      · by_cases hle : (expCoord w a).natAbs ≤ (expCoord w b).natAbs
        · obtain ⟨ha', hb'⟩ := nielsen_step_bound hab w ha0 hle
          let e₁ := TauCeti.FreeGroup.nielsenMul a b hab (-(expCoord w b / expCoord w a))
          have hbound : (expCoord (e₁ w) a).natAbs + (expCoord (e₁ w) b).natAbs ≤ N := by
            dsimp only [e₁]; omega
          obtain ⟨e₂, he₂b, he₂c⟩ := nielsen_clear_pair a b hab N (e₁ w) hbound
          exact ⟨e₁.trans e₂, he₂b, fun c hca hcb ↦ by
            rw [MulEquiv.trans_apply, he₂c c hca hcb, expCoord_nielsenMul]; simp [hcb]⟩
        · obtain ⟨hb', ha'⟩ := nielsen_step_bound hab.symm w hb0 (Nat.lt_of_not_le hle).le
          let e₁ := TauCeti.FreeGroup.nielsenMul b a hab.symm (-(expCoord w a / expCoord w b))
          have hbound : (expCoord (e₁ w) a).natAbs + (expCoord (e₁ w) b).natAbs ≤ N := by
            dsimp only [e₁]; omega
          obtain ⟨e₂, he₂b, he₂c⟩ := nielsen_clear_pair a b hab N (e₁ w) hbound
          exact ⟨e₁.trans e₂, he₂b, fun c hca hcb ↦ by
            rw [MulEquiv.trans_apply, he₂c c hca hcb, expCoord_nielsenMul]; simp [hca]⟩

private lemma nielsen_clear_prefix {s : ℕ} (w : FreeGroup (Fin (s + 1))) :
    ∀ k ≤ s, ∃ e : FreeGroup (Fin (s + 1)) ≃* FreeGroup (Fin (s + 1)),
      ∀ i : Fin (s + 1), 0 < i.val → i.val ≤ k → expCoord (e w) i = 0
  | 0, _ => ⟨MulEquiv.refl _, fun i hi0 hik ↦ by omega⟩
  | k + 1, hk => by
    obtain ⟨e₁, he₁⟩ := nielsen_clear_prefix w k (Nat.le_of_succ_le hk)
    let b : Fin (s + 1) := ⟨k + 1, by omega⟩
    have h0b : (0 : Fin (s + 1)) ≠ b := fun h ↦ by have hv := congrArg Fin.val h; simp [b] at hv
    obtain ⟨e₂, he₂b, he₂c⟩ := nielsen_clear_pair 0 b h0b
      ((expCoord (e₁ w) 0).natAbs + (expCoord (e₁ w) b).natAbs) (e₁ w) le_rfl
    refine ⟨e₁.trans e₂, fun i hi0 hik ↦ ?_⟩
    rw [MulEquiv.trans_apply]
    by_cases hib : i = b
    · subst hib; exact he₂b
    · rw [he₂c i (fun h ↦ by simp [h] at hi0) hib]
      exact he₁ i hi0 (by have : i.val ≠ k + 1 := fun h ↦ hib (Fin.ext h); omega)

/-- **Nielsen normal form for the first generator**: using elementary Nielsen automorphisms and
generator inversion, every word $w \in F_{s+1}$ can be moved into the form $x_0^m w'$ with $m \in
\mathbb{N}$ and $w' \in [F_{s+1}, F_{s+1}]$. -/
theorem nielsen_normalForm_first_gen {s : ℕ} (w : FreeGroup (Fin (s + 1))) :
    ∃ (e : FreeGroup (Fin (s + 1)) ≃* FreeGroup (Fin (s + 1))) (m : ℕ)
      (w' : FreeGroup (Fin (s + 1))),
      w' ∈ _root_.commutator (FreeGroup (Fin (s + 1))) ∧ e w = FreeGroup.of 0 ^ m * w' := by
  obtain ⟨e₀, he₀⟩ := nielsen_clear_prefix w s le_rfl
  have he₀_ne : ∀ i : Fin (s + 1), i ≠ 0 → expCoord (e₀ w) i = 0 := fun i hi ↦
    he₀ i (Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)) (Nat.le_of_lt_succ i.isLt)
  obtain ⟨e, hm0, hmi⟩ : ∃ e : FreeGroup (Fin (s + 1)) ≃* FreeGroup (Fin (s + 1)),
      0 ≤ expCoord (e w) 0 ∧ ∀ i : Fin (s + 1), i ≠ 0 → expCoord (e w) i = 0 := by
    by_cases h0 : 0 ≤ expCoord (e₀ w) 0
    · exact ⟨e₀, h0, he₀_ne⟩
    · exact ⟨e₀.trans TauCeti.FreeGroup.generatorInversion,
        by rw [MulEquiv.trans_apply, expCoord_generatorInversion]; omega,
        fun i hi ↦ by rw [MulEquiv.trans_apply, expCoord_generatorInversion, he₀_ne i hi, neg_zero]⟩
  let m : ℕ := (expCoord (e w) 0).toNat
  let w' : FreeGroup (Fin (s + 1)) := (FreeGroup.of 0 ^ m)⁻¹ * e w
  have hm_eq : (m : ℤ) = expCoord (e w) 0 := Int.toNat_of_nonneg hm0
  have hexp_w' : FreeGroup.expSum w' = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_one]
    ext i
    change expCoord w' i = 0
    rw [show w' = (FreeGroup.of 0 ^ m)⁻¹ * e w from rfl,
      expCoord_mul, expCoord_inv, expCoord_pow, expCoord_of]
    by_cases hi0 : i = 0
    · subst hi0; simp [hm_eq]
    · simp [hi0, Ne.symm, hmi i hi0]
  have hw'_mem : w' ∈ _root_.commutator (FreeGroup (Fin (s + 1))) := by
    rw [← FreeGroup.ker_expSum, MonoidHom.mem_ker]
    exact hexp_w'
  exact ⟨e, m, w', hw'_mem, by simp [w']⟩

/-- Applying an isomorphism `e : FreeGroup α ≃* FreeGroup β` preserves the range of word
evaluation in any group $G$. -/
theorem range_evalWord_eq_of_mulEquiv {α β G : Type*} [Group G]
    (e : FreeGroup α ≃* FreeGroup β) (w : FreeGroup α) :
    Set.range (FreeGroup.evalWord (e w) : (β → G) → G) =
      Set.range (FreeGroup.evalWord w : (α → G) → G) := by
  ext y
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨fun a ↦ FreeGroup.lift g (e (FreeGroup.of a)), ?_⟩
    have hhom : (FreeGroup.lift g).comp e.toMonoidHom =
        FreeGroup.lift (fun a ↦ FreeGroup.lift g (e (FreeGroup.of a))) :=
      FreeGroup.ext_hom _ _ fun _ ↦ by simp
    simpa [FreeGroup.evalWord_def] using (DFunLike.congr_fun hhom w).symm
  · rintro ⟨g, rfl⟩
    refine ⟨fun b ↦ FreeGroup.lift g (e.symm (FreeGroup.of b)), ?_⟩
    have hhom : (FreeGroup.lift g).comp e.symm.toMonoidHom =
        FreeGroup.lift (fun b ↦ FreeGroup.lift g (e.symm (FreeGroup.of b))) :=
      FreeGroup.ext_hom _ _ fun _ ↦ by simp
    simpa [FreeGroup.evalWord_def] using (DFunLike.congr_fun hhom (e w)).symm

end NielsenNormalForm

section FreeNilpotentAndIntWords

private lemma zpow_mul_of_comm_central {Q : Type*} [Group Q] {a b c : Q}
    (hc : ∀ q : Q, Commute q c) (hab : a * b = b * a * c) (y : ℤ) :
    a * b ^ y = b ^ y * a * c ^ y := by
  have hnat : ∀ n : ℕ, a * b ^ n = b ^ n * a * c ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      calc a * b ^ (n + 1) = (a * b ^ n) * b := by rw [pow_succ]; group
        _ = b ^ n * (a * b) * c ^ n := by
            rw [ih, mul_assoc, mul_assoc, ((hc b).symm.pow_left n).eq]; group
        _ = b ^ (n + 1) * a * c ^ (n + 1) := by
            rw [hab, pow_succ b n, pow_succ c n]
            calc b ^ n * (b * a * c) * c ^ n = b ^ n * b * a * (c * c ^ n) := by group
              _ = b ^ n * b * a * (c ^ n * c) := by rw [Commute.pow_right rfl n]
  cases y with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    have hpos := hnat (n + 1)
    have hcb : b ^ (n + 1) * (c ^ (n + 1))⁻¹ = (c ^ (n + 1))⁻¹ * b ^ (n + 1) :=
      ((hc (b ^ (n + 1))).pow_right (n + 1)).inv_right.eq
    rw [zpow_negSucc, zpow_negSucc]
    calc a * (b ^ (n + 1))⁻¹
        = (b ^ (n + 1))⁻¹ * (b ^ (n + 1) * a * c ^ (n + 1)) * (c ^ (n + 1))⁻¹ *
            (b ^ (n + 1))⁻¹ := by
          simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]
      _ = (b ^ (n + 1))⁻¹ * (a * b ^ (n + 1)) * (c ^ (n + 1))⁻¹ * (b ^ (n + 1))⁻¹ := by
          rw [← hpos]
      _ = (b ^ (n + 1))⁻¹ * a * (b ^ (n + 1) * (c ^ (n + 1))⁻¹) * (b ^ (n + 1))⁻¹ := by
          simp only [mul_assoc]
      _ = (b ^ (n + 1))⁻¹ * a * ((c ^ (n + 1))⁻¹ * b ^ (n + 1)) * (b ^ (n + 1))⁻¹ := by
          rw [hcb]
      _ = (b ^ (n + 1))⁻¹ * a * (c ^ (n + 1))⁻¹ := by
          simp only [mul_assoc, mul_inv_cancel, mul_one]

/-- **Free two-step nilpotent group of rank $2$**: the quotient
`FreeGroup (Fin 2) ⧸ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2` is canonically
isomorphic to `TauCeti.HeisenbergGroup ℤ` via `0 ↦ (1, 0, 0)` and `1 ↦ (0, 1, 0)`. -/
@[expose] def freeNilpotentClassTwoHeisenbergEquiv :
    (FreeGroup (Fin 2) ⧸ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2) ≃*
      HeisenbergGroup ℤ :=
  let L₂ : Subgroup (FreeGroup (Fin 2)) := (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2
  let φ : FreeGroup (Fin 2) →* HeisenbergGroup ℤ := FreeGroup.lift ![⟨1, 0, 0⟩, ⟨0, 1, 0⟩]
  -- Step 1: Descend `φ` through the second lower central series term `L₂`.
  have hker : L₂ ≤ φ.ker := by
    rw [← Subgroup.map_eq_bot_iff, ← le_bot_iff]
    have hH : (⊤ : Subgroup (HeisenbergGroup ℤ)).lowerCentralSeries 2 = ⊥ := by
      rw [← le_bot_iff, Subgroup.lowerCentralSeries_succ, Subgroup.top_lowerCentralSeries_one,
        HeisenbergGroup.commutator_eq_zAxis, Subgroup.commutator_le]
      intro g hg h _
      exact commutatorElement_eq_one_iff_mul_comm.mpr
        (Subgroup.mem_center_iff.mp (HeisenbergGroup.zAxis_le_center hg) h).symm
    calc L₂.map φ = ((⊤ : Subgroup (FreeGroup (Fin 2))).map φ).lowerCentralSeries 2 :=
          Subgroup.map_lowerCentralSeries _ φ 2
      _ ≤ (⊤ : Subgroup (HeisenbergGroup ℤ)).lowerCentralSeries 2 :=
          Subgroup.lowerCentralSeries_mono 2 le_top
      _ = ⊥ := hH
  let fwd : (FreeGroup (Fin 2) ⧸ L₂) →* HeisenbergGroup ℤ := QuotientGroup.lift L₂ φ hker
  -- Step 2: Establish the normal-form swap law `a₀ ^ x * b₀ ^ y = b₀ ^ y * a₀ ^ x * c₀ ^ (x * y)`.
  let a₀ : FreeGroup (Fin 2) ⧸ L₂ := QuotientGroup.mk (FreeGroup.of 0)
  let b₀ : FreeGroup (Fin 2) ⧸ L₂ := QuotientGroup.mk (FreeGroup.of 1)
  let c₀ : FreeGroup (Fin 2) ⧸ L₂ := ⁅a₀, b₀⁆
  have hcomm_c₀ : ∀ q : FreeGroup (Fin 2) ⧸ L₂, Commute q c₀ := by
    have hQ : (⊤ : Subgroup (FreeGroup (Fin 2) ⧸ L₂)).lowerCentralSeries 2 = ⊥ := by
      rw [← Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective L₂),
        ← Subgroup.map_lowerCentralSeries _ (QuotientGroup.mk' L₂) 2,
        Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    intro q
    have hcomm : ⁅c₀, q⁆ = 1 := by
      rw [← Subgroup.mem_bot, ← hQ, Subgroup.lowerCentralSeries_succ,
        Subgroup.top_lowerCentralSeries_one]
      exact Subgroup.commutator_mem_commutator
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
        (Subgroup.mem_top _)
    exact (commutatorElement_eq_one_iff_mul_comm.mp hcomm).symm
  have ha₀b₀ : a₀ * b₀ = b₀ * a₀ * c₀ := by
    calc a₀ * b₀ = ⁅a₀, b₀⁆ * b₀ * a₀ := by rw [commutatorElement_def]; group
      _ = b₀ * a₀ * c₀ := (hcomm_c₀ (b₀ * a₀)).symm.eq
  have hswap : ∀ x y : ℤ, a₀ ^ x * b₀ ^ y = b₀ ^ y * a₀ ^ x * c₀ ^ (x * y) := by
    intro x y
    have h1 : a₀ * b₀ ^ y = b₀ ^ y * a₀ * c₀ ^ y := zpow_mul_of_comm_central hcomm_c₀ ha₀b₀ y
    have h2 : b₀ ^ y * a₀ = a₀ * b₀ ^ y * (c₀ ^ y)⁻¹ := by
      calc b₀ ^ y * a₀ = (b₀ ^ y * a₀ * c₀ ^ y) * (c₀ ^ y)⁻¹ := by group
        _ = a₀ * b₀ ^ y * (c₀ ^ y)⁻¹ := by rw [← h1]
    have h3 : b₀ ^ y * a₀ ^ x = a₀ ^ x * b₀ ^ y * ((c₀ ^ y)⁻¹) ^ x :=
      zpow_mul_of_comm_central (fun q ↦ (hcomm_c₀ q).zpow_right y |>.inv_right) h2 x
    calc a₀ ^ x * b₀ ^ y = b₀ ^ y * a₀ ^ x * (((c₀ ^ y)⁻¹) ^ x)⁻¹ := by rw [h3]; group
      _ = b₀ ^ y * a₀ ^ x * c₀ ^ (x * y) := by
          rw [inv_zpow, inv_inv, ← zpow_mul, mul_comm y x]
  -- Step 3: Construct the normal-form inverse homomorphism and verify mutual inverses.
  let inv : HeisenbergGroup ℤ →* (FreeGroup (Fin 2) ⧸ L₂) :=
    { toFun := fun h ↦ b₀ ^ h.y * a₀ ^ h.x * c₀ ^ h.z
      map_one' := by simp
      map_mul' := fun g h ↦ by
        simp only [HeisenbergGroup.mul_x, HeisenbergGroup.mul_y, HeisenbergGroup.mul_z]
        have hcz : ∀ (u : ℤ) (q : FreeGroup (Fin 2) ⧸ L₂), c₀ ^ u * q = q * c₀ ^ u :=
          fun u q ↦ ((hcomm_c₀ q).symm.zpow_left u).eq
        calc b₀ ^ (g.y + h.y) * a₀ ^ (g.x + h.x) * c₀ ^ (g.z + h.z + g.x * h.y)
            = b₀ ^ g.y * (b₀ ^ h.y * a₀ ^ g.x * c₀ ^ (g.x * h.y)) * a₀ ^ h.x *
                (c₀ ^ g.z * c₀ ^ h.z) := by
              rw [zpow_add, zpow_add, add_comm (g.z + h.z), zpow_add, zpow_add]
              calc b₀ ^ g.y * b₀ ^ h.y * (a₀ ^ g.x * a₀ ^ h.x) *
                    (c₀ ^ (g.x * h.y) * (c₀ ^ g.z * c₀ ^ h.z))
                  = b₀ ^ g.y * (b₀ ^ h.y * a₀ ^ g.x) * (a₀ ^ h.x * c₀ ^ (g.x * h.y)) *
                      (c₀ ^ g.z * c₀ ^ h.z) := by group
                _ = b₀ ^ g.y * (b₀ ^ h.y * a₀ ^ g.x) * (c₀ ^ (g.x * h.y) * a₀ ^ h.x) *
                      (c₀ ^ g.z * c₀ ^ h.z) := by rw [← hcz (g.x * h.y) (a₀ ^ h.x)]
                _ = _ := by group
          _ = b₀ ^ g.y * (a₀ ^ g.x * b₀ ^ h.y) * a₀ ^ h.x * (c₀ ^ g.z * c₀ ^ h.z) := by
              rw [← hswap g.x h.y]
          _ = b₀ ^ g.y * a₀ ^ g.x * c₀ ^ g.z * (b₀ ^ h.y * a₀ ^ h.x * c₀ ^ h.z) := by
              have h3 := hcz g.z (b₀ ^ h.y * a₀ ^ h.x)
              calc b₀ ^ g.y * (a₀ ^ g.x * b₀ ^ h.y) * a₀ ^ h.x * (c₀ ^ g.z * c₀ ^ h.z)
                  = b₀ ^ g.y * a₀ ^ g.x * ((b₀ ^ h.y * a₀ ^ h.x) * c₀ ^ g.z) * c₀ ^ h.z := by
                      group
                _ = b₀ ^ g.y * a₀ ^ g.x * (c₀ ^ g.z * (b₀ ^ h.y * a₀ ^ h.x)) * c₀ ^ h.z := by
                      rw [h3]
                _ = b₀ ^ g.y * a₀ ^ g.x * c₀ ^ g.z * (b₀ ^ h.y * a₀ ^ h.x * c₀ ^ h.z) := by
                      group }
  have hleft : inv.comp fwd = MonoidHom.id _ := by
    rw [← MonoidHom.cancel_right (QuotientGroup.mk'_surjective L₂)]
    apply FreeGroup.ext_hom
    intro i; fin_cases i
    · have hfa : fwd a₀ = ⟨1, 0, 0⟩ := by simp [fwd, a₀, φ]
      change inv (fwd a₀) = a₀
      rw [hfa]; change b₀ ^ (0 : ℤ) * a₀ ^ (1 : ℤ) * c₀ ^ (0 : ℤ) = a₀; simp
    · have hfb : fwd b₀ = ⟨0, 1, 0⟩ := by simp [fwd, b₀, φ]
      change inv (fwd b₀) = b₀
      rw [hfb]; change b₀ ^ (1 : ℤ) * a₀ ^ (0 : ℤ) * c₀ ^ (0 : ℤ) = b₀; simp
  have hright : fwd.comp inv = MonoidHom.id _ := by
    have hfa : fwd a₀ = ⟨1, 0, 0⟩ := by simp [fwd, a₀, φ]
    have hfb : fwd b₀ = ⟨0, 1, 0⟩ := by simp [fwd, b₀, φ]
    have hfc : fwd c₀ = ⟨0, 0, 1⟩ := by
      simp [c₀, map_commutatorElement, hfa, hfb, HeisenbergGroup.commutatorElement_eq]
    have hz_x : ∀ x : ℤ, (⟨1, 0, 0⟩ : HeisenbergGroup ℤ) ^ x = ⟨x, 0, 0⟩ := fun x ↦ by
      have h := congrArg MatrixHeisenbergGroup.mulEquivHeisenbergGroup
        (MatrixHeisenbergGroup.zpow_eq (⟨fun _ ↦ 1, 0, 0⟩ : MatrixHeisenbergGroup 1 ℤ) x)
      rw [map_zpow] at h; simpa [zsmul_eq_mul] using h
    have hz_y : ∀ y : ℤ, (⟨0, 1, 0⟩ : HeisenbergGroup ℤ) ^ y = ⟨0, y, 0⟩ := fun y ↦ by
      have h := congrArg MatrixHeisenbergGroup.mulEquivHeisenbergGroup
        (MatrixHeisenbergGroup.zpow_eq (⟨0, fun _ ↦ 1, 0⟩ : MatrixHeisenbergGroup 1 ℤ) y)
      rw [map_zpow] at h; simpa [zsmul_eq_mul] using h
    have hz_z : ∀ z : ℤ, (⟨0, 0, 1⟩ : HeisenbergGroup ℤ) ^ z = ⟨0, 0, z⟩ := fun z ↦ by
      have h := congrArg MatrixHeisenbergGroup.mulEquivHeisenbergGroup
        (MatrixHeisenbergGroup.zpow_eq (⟨0, 0, 1⟩ : MatrixHeisenbergGroup 1 ℤ) z)
      rw [map_zpow] at h; simpa [zsmul_eq_mul] using h
    apply MonoidHom.ext
    intro h
    change fwd (b₀ ^ h.y * a₀ ^ h.x * c₀ ^ h.z) = h
    rw [MonoidHom.map_mul, MonoidHom.map_mul, map_zpow, map_zpow, map_zpow,
      hfb, hfa, hfc, hz_y, hz_x, hz_z]
    ext <;> simp
  MonoidHom.toMulEquiv fwd inv hleft hright

/-- Image of the first generator `0 : Fin 2` under `freeNilpotentClassTwoHeisenbergEquiv`. -/
theorem freeNilpotentClassTwoHeisenbergEquiv_mk_zero :
    freeNilpotentClassTwoHeisenbergEquiv (QuotientGroup.mk (FreeGroup.of (0 : Fin 2))) =
      ⟨1, 0, 0⟩ := rfl

/-- Image of the second generator `1 : Fin 2` under `freeNilpotentClassTwoHeisenbergEquiv`. -/
theorem freeNilpotentClassTwoHeisenbergEquiv_mk_one :
    freeNilpotentClassTwoHeisenbergEquiv (QuotientGroup.mk (FreeGroup.of (1 : Fin 2))) =
      ⟨0, 1, 0⟩ := rfl

/-- Explicit normal-form formula for the inverse isomorphism
`freeNilpotentClassTwoHeisenbergEquiv.symm`. -/
theorem freeNilpotentClassTwoHeisenbergEquiv_symm_apply (h : HeisenbergGroup ℤ) :
    freeNilpotentClassTwoHeisenbergEquiv.symm h =
      (QuotientGroup.mk (FreeGroup.of (1 : Fin 2)) :
          FreeGroup (Fin 2) ⧸ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2) ^ h.y *
        (QuotientGroup.mk (FreeGroup.of (0 : Fin 2)) :
          FreeGroup (Fin 2) ⧸ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2) ^ h.x *
        ⁅(QuotientGroup.mk (FreeGroup.of (0 : Fin 2)) :
          FreeGroup (Fin 2) ⧸ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2),
          (QuotientGroup.mk (FreeGroup.of (1 : Fin 2)) :
          FreeGroup (Fin 2) ⧸ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2)⁆ ^ h.z :=
  rfl

private lemma projXY_evalWord {R : Type*} [Ring R] {s : ℕ}
    (u : FreeGroup (Fin s)) (g : Fin s → HeisenbergGroup R) :
    (FreeGroup.evalWord u g).x =
      ∑ i : Fin s, (Multiplicative.toAdd (FreeGroup.expSum u) i : R) * (g i).x ∧
    (FreeGroup.evalWord u g).y =
      ∑ i : Fin s, (Multiplicative.toAdd (FreeGroup.expSum u) i : R) * (g i).y := by
  have hproj : HeisenbergGroup.projXY (FreeGroup.evalWord u g) =
      ∏ k : Fin s, HeisenbergGroup.projXY (g k) ^
        (Multiplicative.toAdd (FreeGroup.expSum u) k) := by
    rw [FreeGroup.map_evalWord, FreeGroup.evalWord_def]
    exact FreeGroup.lift_apply_eq_prod_zpow (HeisenbergGroup.projXY ∘ g) u
  have h1 := congrArg Multiplicative.toAdd hproj
  rw [HeisenbergGroup.projXY_apply, toAdd_ofAdd, toAdd_prod] at h1
  simp only [toAdd_zpow, HeisenbergGroup.projXY_apply, toAdd_ofAdd] at h1
  exact ⟨by simpa [Prod.fst_sum, zsmul_eq_mul] using congrArg Prod.fst h1,
    by simpa [Prod.snd_sum, zsmul_eq_mul] using congrArg Prod.snd h1⟩

private lemma commutator_evalWord_eq_bilinear {s : ℕ} (u v : FreeGroup (Fin s)) :
    ∃ c : Fin s → Fin s → ℤ, ∀ {R : Type*} [CommRing R] (g : Fin s → HeisenbergGroup R),
      FreeGroup.evalWord ⁅u, v⁆ g =
        ⟨0, 0, ∑ i : Fin s, ∑ j : Fin s,
          if i < j then (c i j : R) * ((g i).x * (g j).y - (g j).x * (g i).y) else 0⟩ := by
  let p : Fin s → ℤ := fun i ↦ Multiplicative.toAdd (FreeGroup.expSum u) i
  let q : Fin s → ℤ := fun j ↦ Multiplicative.toAdd (FreeGroup.expSum v) j
  refine ⟨fun i j ↦ p i * q j - p j * q i, fun {R} _ g ↦ ?_⟩
  rw [FreeGroup.evalWord_commutatorElement, HeisenbergGroup.commutatorElement_eq]
  obtain ⟨hux, huy⟩ := projXY_evalWord u g
  obtain ⟨hvx, hvy⟩ := projXY_evalWord v g
  rw [hux, huy, hvx, hvy]
  ext <;> [rfl; rfl; skip]
  simp only
  have hfull : (∑ i : Fin s, (p i : R) * (g i).x) * (∑ j : Fin s, (q j : R) * (g j).y) -
      (∑ j : Fin s, (q j : R) * (g j).x) * (∑ i : Fin s, (p i : R) * (g i).y) =
      ∑ i : Fin s, ∑ j : Fin s, ((p i * q j - p j * q i : ℤ) : R) * ((g i).x * (g j).y) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast; ring
  rw [hfull]
  have hlt_gt : ∑ i : Fin s, ∑ j : Fin s,
      (if i < j then ((p i * q j - p j * q i : ℤ) : R) * ((g i).x * (g j).y) else 0) +
      ∑ i : Fin s, ∑ j : Fin s,
      (if j < i then ((p i * q j - p j * q i : ℤ) : R) * ((g i).x * (g j).y) else 0) =
      ∑ i : Fin s, ∑ j : Fin s, ((p i * q j - p j * q i : ℤ) : R) * ((g i).x * (g j).y) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji <;> simp [*, lt_asymm]
  have hgt_eq : ∑ i : Fin s, ∑ j : Fin s,
      (if j < i then ((p i * q j - p j * q i : ℤ) : R) * ((g i).x * (g j).y) else 0) =
      - ∑ i : Fin s, ∑ j : Fin s,
        (if i < j then ((p i * q j - p j * q i : ℤ) : R) * ((g j).x * (g i).y) else 0) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> push_cast <;> ring
  rw [← hlt_gt, hgt_eq]
  symm
  calc ∑ i : Fin s, ∑ j : Fin s,
      (if i < j then ((p i * q j - p j * q i : ℤ) : R) * ((g i).x * (g j).y - (g j).x * (g i).y)
        else 0)
      = ∑ i : Fin s, ∑ j : Fin s,
          ((if i < j then ((p i * q j - p j * q i : ℤ) : R) * ((g i).x * (g j).y) else 0) -
           (if i < j then ((p i * q j - p j * q i : ℤ) : R) * ((g j).x * (g i).y) else 0)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp [mul_sub]
    _ = _ := by
        simp only [Finset.sum_sub_distrib]
        ring

/-- Any word in `_root_.commutator (FreeGroup (Fin s))` evaluates on `HeisenbergGroup R` to a
central element `(0, 0, ∑_{i < j} c_{ij} (x_i y_j - x_j y_i))` given by an alternating integral
bilinear form. -/
theorem evalWord_commutator_heisenberg_eq_bilinear {R : Type*} [CommRing R] {s : ℕ}
    {w' : FreeGroup (Fin s)} (hw' : w' ∈ _root_.commutator (FreeGroup (Fin s))) :
    ∃ c : Fin s → Fin s → ℤ, ∀ g : Fin s → HeisenbergGroup R,
      FreeGroup.evalWord w' g =
        ⟨0, 0, ∑ i, ∑ j,
          if i < j then (c i j : R) * ((g i).x * (g j).y - (g j).x * (g i).y) else 0⟩ := by
  rw [commutator_eq_closure] at hw'
  induction hw' using Subgroup.closure_induction with
  | mem _ hx =>
    obtain ⟨u, v, rfl⟩ := hx
    obtain ⟨c, hc⟩ := commutator_evalWord_eq_bilinear u v
    exact ⟨c, fun g ↦ hc g⟩
  | one =>
    refine ⟨fun _ _ ↦ 0, fun _ ↦ ?_⟩
    ext <;> simp
  | mul u v _ _ hu hv =>
    obtain ⟨c₁, hc₁⟩ := hu
    obtain ⟨c₂, hc₂⟩ := hv
    refine ⟨fun i j ↦ c₁ i j + c₂ i j, fun g ↦ ?_⟩
    rw [FreeGroup.evalWord_mul, hc₁ g, hc₂ g]
    ext
    · simp
    · simp
    · simp only [HeisenbergGroup.mul_z, Int.cast_add, add_zero, zero_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> [ring; simp]
  | inv u _ hu =>
    obtain ⟨c₁, hc₁⟩ := hu
    refine ⟨fun i j ↦ -c₁ i j, fun g ↦ ?_⟩
    rw [FreeGroup.evalWord_inv, hc₁ g]
    ext
    · simp
    · simp
    · simp only [HeisenbergGroup.inv_z, mul_zero, add_zero, Int.cast_neg,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> [ring; simp]

private lemma altBilinear_mul_add_closed {s : ℕ} (c : Fin s → Fin s → ℤ)
    (a₁ a₂ : ℤ) (x₁ y₁ x₂ y₂ : Fin s → ℤ)
    (ha₁ : a₁ = ∑ i, ∑ j, if i < j then c i j * (x₁ i * y₁ j - x₁ j * y₁ i) else 0)
    (ha₂ : a₂ = ∑ i, ∑ j, if i < j then c i j * (x₂ i * y₂ j - x₂ j * y₂ i) else 0) :
    ∃ x y : Fin s → ℤ,
      a₁ + a₂ = ∑ i, ∑ j, if i < j then c i j * (x i * y j - x j * y i) else 0 := by
  let B (u v : Fin s → ℤ) : ℤ :=
    ∑ i, ∑ j, if i < j then c i j * (u i * v j - u j * v i) else 0
  -- Step 1: Verify bilinearity of `B`.
  have hB_add_left : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v := fun u₁ u₂ v ↦ by
    simp only [B, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  have hB_add_right : ∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂ := fun u v₁ v₂ ↦ by
    simp only [B, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  have hB_smul_left : ∀ (k : ℤ) u v, B (fun i ↦ k * u i) v = k * B u v := fun k u v ↦ by
    simp only [B, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  have hB_smul_right : ∀ (k : ℤ) u v, B u (fun i ↦ k * v i) = k * B u v := fun k u v ↦ by
    simp only [B, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  -- Step 2: If `B` takes a positive value, its least positive value `d` divides all values of `B`.
  by_cases hpos : ∃ u v : Fin s → ℤ, 0 < B u v
  · classical
    let P : ℕ → Prop := fun d ↦ 0 < d ∧ ∃ u v : Fin s → ℤ, B u v = (d : ℤ)
    have hP : ∃ d : ℕ, P d := by
      obtain ⟨u, v, huv⟩ := hpos
      exact ⟨(B u v).toNat, by omega, u, v, by omega⟩
    let d : ℕ := Nat.find hP
    obtain ⟨hd_pos, u₀, v₀, hd_eq⟩ := Nat.find_spec hP
    have hd_ne : (d : ℤ) ≠ 0 := by omega
    have hmod_zero : ∀ x : ℤ,
        (∃ u' v' : Fin s → ℤ, B u' v' = x % (d : ℤ)) → (d : ℤ) ∣ x := by
      intro x ⟨u', v', huv'⟩
      have hnonneg : 0 ≤ x % (d : ℤ) := Int.emod_nonneg _ hd_ne
      have hlt : x % (d : ℤ) < (d : ℤ) := by
        simpa [abs_of_pos (by omega : (0 : ℤ) < d)] using Int.emod_lt_abs x hd_ne
      have hrem : x % (d : ℤ) = 0 := by
        by_contra hne
        have hspec : P (x % (d : ℤ)).toNat := ⟨by omega, u', v', by omega⟩
        have hle := Nat.find_min' hP hspec
        omega
      exact ⟨x / (d : ℤ), by linarith [Int.emod_add_mul_ediv x (d : ℤ)]⟩
    have hd_dvd : ∀ u v : Fin s → ℤ, (d : ℤ) ∣ B u v := by
      intro u v
      have hdv1 : (d : ℤ) ∣ B u₀ v := by
        refine hmod_zero _ ⟨u₀, fun i ↦ v i - (B u₀ v / (d : ℤ)) * v₀ i, ?_⟩
        have hv_eq : (fun i ↦ v i - (B u₀ v / (d : ℤ)) * v₀ i) =
            v + (fun i ↦ (-(B u₀ v / (d : ℤ))) * v₀ i) := by ext i; simp [sub_eq_add_neg]
        rw [hv_eq, hB_add_right, hB_smul_right, hd_eq]
        linarith [Int.emod_add_mul_ediv (B u₀ v) (d : ℤ)]
      have hdv2 : (d : ℤ) ∣ B u v₀ := by
        refine hmod_zero _ ⟨fun i ↦ u i - (B u v₀ / (d : ℤ)) * u₀ i, v₀, ?_⟩
        have hu_eq : (fun i ↦ u i - (B u v₀ / (d : ℤ)) * u₀ i) =
            u + (fun i ↦ (-(B u v₀ / (d : ℤ))) * u₀ i) := by ext i; simp [sub_eq_add_neg]
        rw [hu_eq, hB_add_left, hB_smul_left, hd_eq]
        linarith [Int.emod_add_mul_ediv (B u v₀) (d : ℤ)]
      obtain ⟨a, ha_eq⟩ := hdv1
      obtain ⟨b, hb_eq⟩ := hdv2
      let u' : Fin s → ℤ := fun i ↦ u i - b * u₀ i
      let v' : Fin s → ℤ := fun i ↦ v i - a * v₀ i
      have hu'_eq : u' = u + (fun i ↦ (-b) * u₀ i) := by ext i; simp [u', sub_eq_add_neg]
      have hv'_eq : v' = v + (fun i ↦ (-a) * v₀ i) := by ext i; simp [v', sub_eq_add_neg]
      have hu₀v' : B u₀ v' = 0 := by
        rw [hv'_eq, hB_add_right, hB_smul_right, hd_eq, ha_eq]; ring
      have hu'v₀ : B u' v₀ = 0 := by
        rw [hu'_eq, hB_add_left, hB_smul_left, hd_eq, hb_eq]; ring
      have hdv3 : (d : ℤ) ∣ B u' v' := by
        refine hmod_zero _
          ⟨fun i ↦ (-(B u' v' / (d : ℤ))) * u₀ i + u' i, v₀ + v', ?_⟩
        have hleft : (fun i ↦ (-(B u' v' / (d : ℤ))) * u₀ i + u' i) =
            (fun i ↦ (-(B u' v' / (d : ℤ))) * u₀ i) + u' := rfl
        rw [hleft, hB_add_left, hB_add_right, hB_add_right, hB_smul_left, hB_smul_left,
          hd_eq, hu₀v', hu'v₀]
        linarith [Int.emod_add_mul_ediv (B u' v') (d : ℤ)]
      have hB_uv' : B u v = B u' v' + a * (d : ℤ) * b + b * (d : ℤ) * a - a * b * (d : ℤ) := by
        rw [hu'_eq, hv'_eq, hB_add_left, hB_add_right, hB_add_right, hB_smul_left, hB_smul_left,
          hB_smul_right, hB_smul_right, ha_eq, hb_eq, hd_eq]
        ring
      obtain ⟨k, hk⟩ := hdv3
      exact ⟨k + a * b, by rw [hB_uv', hk]; ring⟩
    obtain ⟨k₁, hk₁⟩ := hd_dvd x₁ y₁
    obtain ⟨k₂, hk₂⟩ := hd_dvd x₂ y₂
    refine ⟨fun i ↦ (k₁ + k₂) * u₀ i, v₀, ?_⟩
    change a₁ + a₂ = B (fun i ↦ (k₁ + k₂) * u₀ i) v₀
    rw [hB_smul_left, hd_eq, ha₁, ha₂]
    change B x₁ y₁ + B x₂ y₂ = (k₁ + k₂) * (d : ℤ)
    rw [hk₁, hk₂]; ring
  -- Step 3: Otherwise `B ≡ 0` and `(0, 0)` realizes `a₁ + a₂ = 0`.
  · have hzero : ∀ u v : Fin s → ℤ, B u v = 0 := fun u v ↦ by
      have h1 : B u v ≤ 0 := by by_contra h; exact hpos ⟨u, v, Int.lt_of_not_ge h⟩
      have h2 : B (fun i ↦ (-1) * u i) v ≤ 0 := by
        by_contra h; exact hpos ⟨_, v, Int.lt_of_not_ge h⟩
      rw [hB_smul_left] at h2; omega
    refine ⟨0, 0, ?_⟩
    rw [ha₁, ha₂]
    change B x₁ y₁ + B x₂ y₂ = B 0 0
    rw [hzero x₁ y₁, hzero x₂ y₂, hzero 0 0, add_zero]

private lemma solve_congr_prime_pow {t : ℕ} (α β : Fin t → ℤ) (γ : Fin t → Fin t → ℤ)
    (u₁ v₁ u₂ v₂ : Fin t → ℤ) (p k : ℕ) (hp : p.Prime) :
    let L (u v : Fin t → ℤ) : ℤ := ∑ j, (α j * v j - β j * u j)
    let Q (u v : Fin t → ℤ) : ℤ :=
      ∑ i, ∑ j, if i < j then γ i j * (u i * v j - u j * v i) else 0
    ∃ u v : Fin t → ℤ, ((p ^ k : ℕ) : ℤ) ∣ L u v + Q u v - (L u₁ v₁ + Q u₁ v₁ + Q u₂ v₂) := by
  intro L Q
  classical
  -- Step 1: Extract the maximal `e ≤ k` with `p ^ e` dividing all coefficients of `L` and `Q`.
  let T : ℤ := L u₁ v₁ + Q u₁ v₁ + Q u₂ v₂
  let ok (e : ℕ) : Prop :=
    (∀ j, ((p ^ e : ℕ) : ℤ) ∣ α j) ∧ (∀ j, ((p ^ e : ℕ) : ℤ) ∣ β j) ∧
    (∀ i j, i < j → ((p ^ e : ℕ) : ℤ) ∣ γ i j)
  let S : Finset ℕ := (Finset.range (k + 1)).filter ok
  let e : ℕ := S.max' ⟨0, by simp [S, ok]⟩
  have he_mem : e ∈ S := Finset.max'_mem S ⟨0, by simp [S, ok]⟩
  have he_le : e ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp he_mem).1)
  have he_ok : ok e := (Finset.mem_filter.mp he_mem).2
  have hpe_T : ((p ^ e : ℕ) : ℤ) ∣ T := by
    refine dvd_add (dvd_add ?_ ?_) ?_
    · exact Finset.dvd_sum fun j _ ↦ dvd_sub (dvd_mul_of_dvd_left (he_ok.1 j) _)
        (dvd_mul_of_dvd_left (he_ok.2.1 j) _)
    all_goals
      refine Finset.dvd_sum fun i _ ↦ Finset.dvd_sum fun j _ ↦ ?_
      split_ifs with hij
      · exact dvd_mul_of_dvd_left (he_ok.2.2 i j hij) _
      · exact dvd_zero _
  obtain ⟨T', hT'⟩ := hpe_T
  have hT'' : L u₁ v₁ + Q u₁ v₁ + Q u₂ v₂ = ((p ^ e : ℕ) : ℤ) * T' := hT'
  -- Step 2: Handle `e = k` trivially; when `e < k`, solve on a single basis pair via Bézout.
  by_cases hek : e = k
  · refine ⟨0, 0, ?_⟩
    have hL0 : L 0 0 = 0 := by simp [L]
    have hQ0 : Q 0 0 = 0 := by simp [Q]
    rw [hL0, hQ0, zero_add, zero_sub, ← hek]
    exact dvd_neg.mpr ⟨T', hT''⟩
  · have hnot : ¬ ok (e + 1) := fun hok ↦ by
      have hle' := Finset.le_max' S (e + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hok⟩)
      omega
    have cop_of_not_dvd : ∀ z : ℤ, ¬ (p : ℤ) ∣ z → IsCoprime z ((p ^ k : ℕ) : ℤ) := fun z hz ↦ by
      have hcop : z.natAbs.Coprime (p ^ k) :=
        (hp.coprime_iff_not_dvd.mpr fun h ↦ hz (Int.natCast_dvd.mpr h)).symm.pow_right k
      exact Int.isCoprime_iff_gcd_eq_one.mpr hcop.gcd_eq_one
    have ndvd_quot : ∀ {z a₀ : ℤ}, z = ((p ^ e : ℕ) : ℤ) * a₀ →
        ¬ ((p ^ (e + 1) : ℕ) : ℤ) ∣ z → ¬ (p : ℤ) ∣ a₀ := by
      rintro z a₀ hz hndvd ⟨q, hq⟩
      exact hndvd ⟨q, by rw [hz, hq, pow_succ]; push_cast; ring⟩
    by_cases hα : ∃ j₀, ¬ ((p ^ (e + 1) : ℕ) : ℤ) ∣ α j₀
    · obtain ⟨j₀, hj₀⟩ := hα
      obtain ⟨a₀, ha₀⟩ := he_ok.1 j₀
      obtain ⟨s, r, hsr⟩ := cop_of_not_dvd a₀ (ndvd_quot ha₀ hj₀)
      refine ⟨0, Pi.single j₀ (s * T'), -((p ^ e : ℕ) : ℤ) * r * T', ?_⟩
      have hQ0 : Q 0 (Pi.single j₀ (s * T')) = 0 := by simp [Q]
      have hL0 : L 0 (Pi.single j₀ (s * T')) = α j₀ * (s * T') := by simp [L, Pi.single_apply]
      rw [hL0, hQ0, add_zero, ha₀, hT'']
      have h1 : s * a₀ = 1 - r * ((p ^ k : ℕ) : ℤ) := by linarith
      calc ((p ^ e : ℕ) : ℤ) * a₀ * (s * T') - ((p ^ e : ℕ) : ℤ) * T'
          = ((p ^ e : ℕ) : ℤ) * ((1 - r * ((p ^ k : ℕ) : ℤ)) * T' - T') := by
              rw [← h1]; ring
        _ = ((p ^ k : ℕ) : ℤ) * (-((p ^ e : ℕ) : ℤ) * r * T') := by ring
    · push Not at hα
      by_cases hβ : ∃ j₀, ¬ ((p ^ (e + 1) : ℕ) : ℤ) ∣ β j₀
      · obtain ⟨j₀, hj₀⟩ := hβ
        obtain ⟨b₀, hb₀⟩ := he_ok.2.1 j₀
        obtain ⟨s, r, hsr⟩ := cop_of_not_dvd b₀ (ndvd_quot hb₀ hj₀)
        refine ⟨Pi.single j₀ (-(s * T')), 0, -((p ^ e : ℕ) : ℤ) * r * T', ?_⟩
        have hQ0 : Q (Pi.single j₀ (-(s * T'))) 0 = 0 := by simp [Q]
        have hL0 : L (Pi.single j₀ (-(s * T'))) 0 = β j₀ * (s * T') := by simp [L, Pi.single_apply]
        rw [hL0, hQ0, add_zero, hb₀, hT'']
        have h1 : s * b₀ = 1 - r * ((p ^ k : ℕ) : ℤ) := by linarith
        calc ((p ^ e : ℕ) : ℤ) * b₀ * (s * T') - ((p ^ e : ℕ) : ℤ) * T'
            = ((p ^ e : ℕ) : ℤ) * ((1 - r * ((p ^ k : ℕ) : ℤ)) * T' - T') := by
                rw [← h1]; ring
          _ = ((p ^ k : ℕ) : ℤ) * (-((p ^ e : ℕ) : ℤ) * r * T') := by ring
      · push Not at hβ
        have hγ : ∃ i₀ j₀, i₀ < j₀ ∧ ¬ ((p ^ (e + 1) : ℕ) : ℤ) ∣ γ i₀ j₀ := by
          by_contra hno; push Not at hno; exact hnot ⟨hα, hβ, hno⟩
        obtain ⟨i₀, j₀, hij, hγij⟩ := hγ
        obtain ⟨a₀, ha₀⟩ := he_ok.1 j₀
        obtain ⟨b₀, hb₀⟩ := he_ok.2.1 i₀
        obtain ⟨c₀, hc₀⟩ := he_ok.2.2 i₀ j₀ hij
        have hpe_pos : (0 : ℤ) < ((p ^ e : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos e
        have ha₀_dvd : (p : ℤ) ∣ a₀ := by
          obtain ⟨q, hq⟩ := hα j₀
          exact ⟨q, mul_left_cancel₀ hpe_pos.ne' (by rw [← ha₀, hq, pow_succ]; push_cast; ring)⟩
        have hac_ndvd : ¬ (p : ℤ) ∣ a₀ + c₀ := fun h ↦
          ndvd_quot hc₀ hγij ((Int.dvd_add_right ha₀_dvd).mp h)
        obtain ⟨s, r, hsr⟩ := cop_of_not_dvd (a₀ + c₀) hac_ndvd
        let w : ℤ := s * (T' + b₀)
        refine ⟨Pi.single i₀ 1, Pi.single j₀ w, -((p ^ e : ℕ) : ℤ) * r * (T' + b₀), ?_⟩
        have hL_val : L (Pi.single i₀ 1) (Pi.single j₀ w) = α j₀ * w - β i₀ := by
          simp [L, Pi.single_apply]
        have hQ_val : Q (Pi.single i₀ 1) (Pi.single j₀ w) = γ i₀ j₀ * w := by
          dsimp [Q]
          rw [Finset.sum_eq_single i₀]
          · rw [Finset.sum_eq_single j₀]
            · simp [hij, hij.ne]
            · intro j _ hjj₀; simp [Pi.single_apply, hjj₀, hij.ne]
            · intro h; exact absurd (Finset.mem_univ j₀) h
          · intro i _ hii₀
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            by_cases hij₀ : i = j₀
            · subst hij₀; by_cases hji₀ : j = i₀ <;>
                [subst hji₀; skip] <;> simp [hij.asymm, Pi.single_eq_of_ne, *]
            · simp [Pi.single_eq_of_ne hii₀, Pi.single_eq_of_ne hij₀]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        rw [hL_val, hQ_val, ha₀, hb₀, hc₀, hT'']
        have h1 : s * (a₀ + c₀) = 1 - r * ((p ^ k : ℕ) : ℤ) := by linarith
        calc ((p ^ e : ℕ) : ℤ) * a₀ * w - ((p ^ e : ℕ) : ℤ) * b₀ +
              ((p ^ e : ℕ) : ℤ) * c₀ * w - ((p ^ e : ℕ) : ℤ) * T'
            = ((p ^ e : ℕ) : ℤ) * ((1 - r * ((p ^ k : ℕ) : ℤ)) * (T' + b₀) - (T' + b₀)) := by
                simp only [w, ← h1]; ring
          _ = ((p ^ k : ℕ) : ℤ) * (-((p ^ e : ℕ) : ℤ) * r * (T' + b₀)) := by ring

private lemma solve_congr_nat {t : ℕ} (α β : Fin t → ℤ) (γ : Fin t → Fin t → ℤ)
    (u₁ v₁ u₂ v₂ : Fin t → ℤ) :
    ∀ m : ℕ, 0 < m →
    let L (u v : Fin t → ℤ) : ℤ := ∑ j, (α j * v j - β j * u j)
    let Q (u v : Fin t → ℤ) : ℤ :=
      ∑ i, ∑ j, if i < j then γ i j * (u i * v j - u j * v i) else 0
    ∃ u v : Fin t → ℤ, (m : ℤ) ∣ L u v + Q u v - (L u₁ v₁ + Q u₁ v₁ + Q u₂ v₂) := by
  intro m hm
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro L Q
    by_cases hm1 : m = 1
    · subst hm1; exact ⟨0, 0, one_dvd _⟩
    · -- Step 1: Split `m = a * b` with `a = p ^ d` a prime power coprime to `b`.
      let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      let d := m.factorization p
      have hd : 0 < d := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        ((Nat.mem_primeFactors_of_ne_zero hm.ne').mpr ⟨hp, Nat.minFac_dvd m⟩))
      let a := p ^ d
      let b := m / a
      have hab : a * b = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
      have hcop : a.Coprime b := (Nat.coprime_ordCompl hp hm.ne').pow_left d
      have hb_pos : 0 < b := Nat.pos_of_ne_zero fun hb0 ↦ hm.ne' (by rw [← hab, hb0, mul_zero])
      by_cases hb1 : b = 1
      · rw [show m = p ^ d by rw [← hab, hb1, mul_one]]
        exact solve_congr_prime_pow α β γ u₁ v₁ u₂ v₂ p d hp
      · -- Step 2: Solve modulo `a` and `b` separately and recombine via CRT.
        have hblt : b < m := by
          have := lt_mul_of_one_lt_left hb_pos (one_lt_pow₀ hp.one_lt hd.ne')
          rwa [hab] at this
        obtain ⟨ua, va, hua⟩ := solve_congr_prime_pow α β γ u₁ v₁ u₂ v₂ p d hp
        obtain ⟨ub, vb, hub⟩ := ih b hblt hb_pos
        obtain ⟨x, y, hxy⟩ := Nat.isCoprime_iff_coprime.mpr hcop
        let u : Fin t → ℤ := fun i ↦ ua i * (y * (b : ℤ)) + ub i * (x * (a : ℤ))
        let v : Fin t → ℤ := fun i ↦ va i * (y * (b : ℤ)) + vb i * (x * (a : ℤ))
        have hcrt_left : ∀ r₁ r₂ : ℤ, (a : ℤ) ∣ r₁ * (y * (b : ℤ)) + r₂ * (x * (a : ℤ)) - r₁ :=
          fun r₁ r₂ ↦ ⟨x * (r₂ - r₁), by
            have h1 : y * (b : ℤ) - 1 = -(x * (a : ℤ)) := by linarith
            calc r₁ * (y * (b : ℤ)) + r₂ * (x * (a : ℤ)) - r₁
                = r₁ * (y * (b : ℤ) - 1) + r₂ * (x * (a : ℤ)) := by ring
              _ = (a : ℤ) * (x * (r₂ - r₁)) := by rw [h1]; ring⟩
        have hcrt_right : ∀ r₁ r₂ : ℤ, (b : ℤ) ∣ r₁ * (y * (b : ℤ)) + r₂ * (x * (a : ℤ)) - r₂ :=
          fun r₁ r₂ ↦ ⟨y * (r₁ - r₂), by
            have h1 : x * (a : ℤ) - 1 = -(y * (b : ℤ)) := by linarith
            calc r₁ * (y * (b : ℤ)) + r₂ * (x * (a : ℤ)) - r₂
                = r₁ * (y * (b : ℤ)) + r₂ * (x * (a : ℤ) - 1) := by ring
              _ = (b : ℤ) * (y * (r₁ - r₂)) := by rw [h1]; ring⟩
        have hF_mod : ∀ (M : ℤ) (u' v' : Fin t → ℤ),
            (∀ i, M ∣ u i - u' i) → (∀ i, M ∣ v i - v' i) →
            M ∣ (L u v + Q u v) - (L u' v' + Q u' v') := by
          intro M u' v' hu' hv'
          have hL : M ∣ L u v - L u' v' := by
            rw [show L u v - L u' v' = ∑ j, (α j * (v j - v' j) - β j * (u j - u' j)) by
              simp only [L, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring]
            exact Finset.dvd_sum fun j _ ↦
              dvd_sub (dvd_mul_of_dvd_right (hv' j) _) (dvd_mul_of_dvd_right (hu' j) _)
          have hQ : M ∣ Q u v - Q u' v' := by
            rw [show Q u v - Q u' v' = ∑ i, ∑ j, if i < j then γ i j *
                ((u i - u' i) * v j + u' i * (v j - v' j) -
                  ((u j - u' j) * v i + u' j * (v i - v' i))) else 0 by
              simp only [Q, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦
                Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring]
            refine Finset.dvd_sum fun i _ ↦ Finset.dvd_sum fun j _ ↦ ?_
            split_ifs
            · exact dvd_mul_of_dvd_right (dvd_sub
                (dvd_add (dvd_mul_of_dvd_left (hu' i) _) (dvd_mul_of_dvd_right (hv' j) _))
                (dvd_add (dvd_mul_of_dvd_left (hu' j) _) (dvd_mul_of_dvd_right (hv' i) _))) _
            · exact dvd_zero _
          rw [show (L u v + Q u v) - (L u' v' + Q u' v') =
              (L u v - L u' v') + (Q u v - Q u' v') by ring]
          exact dvd_add hL hQ
        obtain ⟨ka, hka⟩ : (a : ℤ) ∣ L u v + Q u v - (L u₁ v₁ + Q u₁ v₁ + Q u₂ v₂) := by
          have h1 := hF_mod a ua va
            (fun i ↦ hcrt_left (ua i) (ub i)) (fun i ↦ hcrt_left (va i) (vb i))
          rw [show L u v + Q u v - (L u₁ v₁ + Q u₁ v₁ + Q u₂ v₂) =
              ((L u v + Q u v) - (L ua va + Q ua va)) +
                (L ua va + Q ua va - (L u₁ v₁ + Q u₁ v₁ + Q u₂ v₂)) by ring]
          exact dvd_add h1 hua
        obtain ⟨kb, hkb⟩ : (b : ℤ) ∣ L u v + Q u v - (L u₁ v₁ + Q u₁ v₁ + Q u₂ v₂) := by
          have h1 := hF_mod b ub vb
            (fun i ↦ hcrt_right (ua i) (ub i)) (fun i ↦ hcrt_right (va i) (vb i))
          rw [show L u v + Q u v - (L u₁ v₁ + Q u₁ v₁ + Q u₂ v₂) =
              ((L u v + Q u v) - (L ub vb + Q ub vb)) +
                (L ub vb + Q ub vb - (L u₁ v₁ + Q u₁ v₁ + Q u₂ v₂)) by ring]
          exact dvd_add h1 hub
        refine ⟨u, v, x * kb + y * ka, ?_⟩
        rw [← hab]; push_cast
        have hz : L u v + Q u v - (L u₁ v₁ + Q u₁ v₁ + Q u₂ v₂) =
            (L u v + Q u v - (L u₁ v₁ + Q u₁ v₁ + Q u₂ v₂)) * (x * (a : ℤ) + y * (b : ℤ)) := by
          rw [hxy, mul_one]
        conv_lhs => rw [hz]
        calc (L u v + Q u v - (L u₁ v₁ + Q u₁ v₁ + Q u₂ v₂)) * (x * (a : ℤ) + y * (b : ℤ))
            = (L u v + Q u v - (L u₁ v₁ + Q u₁ v₁ + Q u₂ v₂)) * (x * (a : ℤ)) +
                (L u v + Q u v - (L u₁ v₁ + Q u₁ v₁ + Q u₂ v₂)) * (y * (b : ℤ)) := by ring
          _ = ((b : ℤ) * kb) * (x * (a : ℤ)) + ((a : ℤ) * ka) * (y * (b : ℤ)) :=
                congr_arg₂ (· + ·) (congr_arg (· * (x * (a : ℤ))) hkb)
                  (congr_arg (· * (y * (b : ℤ))) hka)
          _ = (a : ℤ) * (b : ℤ) * (x * kb + y * ka) := by ring

/-- **Verbal commutator closure in the integer Heisenberg group**: for any word
$w \in F_s$, if $g$ lies in the word image $w(\mathbb{H}(\mathbb{Z}))$ and $h$ lies in
$w(\mathbb{H}(\mathbb{Z})) \cap [\mathbb{H}(\mathbb{Z}), \mathbb{H}(\mathbb{Z})]$, then
$g h \in w(\mathbb{H}(\mathbb{Z}))$. -/
theorem mul_mem_range_evalWord_heisenberg_of_mem_commutator {s : ℕ} (w : FreeGroup (Fin s))
    {g h : HeisenbergGroup ℤ}
    (hg : g ∈ Set.range (FreeGroup.evalWord w : (Fin s → HeisenbergGroup ℤ) → _))
    (hh : h ∈ Set.range (FreeGroup.evalWord w : (Fin s → HeisenbergGroup ℤ) → _) ∩
      (_root_.commutator (HeisenbergGroup ℤ) : Set (HeisenbergGroup ℤ))) :
    g * h ∈ Set.range (FreeGroup.evalWord w : (Fin s → HeisenbergGroup ℤ) → _) := by
  cases s with
  | zero =>
    have hw : w = 1 := Subsingleton.elim w 1
    subst hw; obtain ⟨_, rfl⟩ := hg; obtain ⟨⟨_, rfl⟩, _⟩ := hh; exact ⟨1, by simp⟩
  | succ t =>
    -- Step 1: Reduce `w` via Nielsen normal form to `x₀ ^ m * w'` with `w'` a commutator word.
    obtain ⟨e, m, w', hw', hew⟩ := FreeGroup.nielsen_normalForm_first_gen w
    rw [← FreeGroup.range_evalWord_eq_of_mulEquiv e w, hew] at hg hh ⊢
    obtain ⟨c, hc⟩ := evalWord_commutator_heisenberg_eq_bilinear (R := ℤ) hw'
    obtain ⟨hhx, hhy⟩ :=
      HeisenbergGroup.mem_zAxis_iff.mp (HeisenbergGroup.commutator_eq_zAxis (R := ℤ) ▸ hh.2)
    let B (x y : Fin (t + 1) → ℤ) : ℤ :=
      ∑ i, ∑ j, if i < j then c i j * (x i * y j - x j * y i) else 0
    have heval : ∀ f : Fin (t + 1) → HeisenbergGroup ℤ,
        FreeGroup.evalWord (FreeGroup.of 0 ^ m * w') f =
          ⟨(m : ℤ) * (f 0).x, (m : ℤ) * (f 0).y,
            (m : ℤ) * (f 0).z + (m.choose 2 : ℤ) * ((f 0).x * (f 0).y) +
              B (fun i ↦ (f i).x) (fun i ↦ (f i).y)⟩ := fun f ↦ by
      rw [FreeGroup.evalWord_mul, FreeGroup.evalWord_pow, FreeGroup.evalWord_of,
        HeisenbergGroup.pow_eq, hc f]
      ext <;> simp [B]
    obtain ⟨f₁, hf₁⟩ := hg
    obtain ⟨f₂, hf₂⟩ := hh.1
    rw [heval f₁] at hf₁; rw [heval f₂] at hf₂
    -- Step 2: Handle `m = 0` via additive closure of the alternating bilinear form `B`.
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hch0 : Nat.choose 0 2 = 0 := rfl
      have hg_eq : g = ⟨0, 0, B (fun i ↦ (f₁ i).x) (fun i ↦ (f₁ i).y)⟩ := by
        simpa [hch0] using hf₁.symm
      have hh_eq : h = ⟨0, 0, B (fun i ↦ (f₂ i).x) (fun i ↦ (f₂ i).y)⟩ := by
        simpa [hch0] using hf₂.symm
      obtain ⟨x, y, hxy⟩ := altBilinear_mul_add_closed c g.z h.z
        (fun i ↦ (f₁ i).x) (fun i ↦ (f₁ i).y) (fun i ↦ (f₂ i).x) (fun i ↦ (f₂ i).y)
        (by rw [hg_eq]) (by rw [hh_eq])
      refine ⟨fun i ↦ ⟨x i, y i, 0⟩, ?_⟩
      rw [heval]; ext <;> simp [hg_eq, hh_eq, hch0, ← hxy, B]
    -- Step 3: For `m > 0`, split off index `0` and solve the residual congruence mod `m`.
    · have hmZ : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm_pos.ne'
      have hx₂0 : (f₂ 0).x = 0 := by
        have hx := congrArg HeisenbergGroup.x hf₂
        simp only [hhx, mul_eq_zero] at hx
        exact hx.resolve_left hmZ
      have hy₂0 : (f₂ 0).y = 0 := by
        have hy := congrArg HeisenbergGroup.y hf₂
        simp only [hhy, mul_eq_zero] at hy
        exact hy.resolve_left hmZ
      let α : Fin t → ℤ := fun j ↦ c 0 j.succ * (f₁ 0).x
      let β : Fin t → ℤ := fun j ↦ c 0 j.succ * (f₁ 0).y
      let γ : Fin t → Fin t → ℤ := fun i j ↦ c i.succ j.succ
      let L (u v : Fin t → ℤ) : ℤ := ∑ j, (α j * v j - β j * u j)
      let Q (u v : Fin t → ℤ) : ℤ :=
        ∑ i, ∑ j, if i < j then γ i j * (u i * v j - u j * v i) else 0
      have hB_split : ∀ (x y : Fin (t + 1) → ℤ),
          B x y = ∑ j : Fin t, c 0 j.succ * (x 0 * y j.succ - x j.succ * y 0) +
            Q (fun i ↦ x i.succ) (fun i ↦ y i.succ) := fun x y ↦ by
        simp only [B, Fin.sum_univ_succ, lt_self_iff_false, ↓reduceIte, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Fin.not_lt_zero, ↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [Fin.succ_lt_succ_iff, γ]
      let u₁ : Fin t → ℤ := fun i ↦ (f₁ i.succ).x
      let v₁ : Fin t → ℤ := fun i ↦ (f₁ i.succ).y
      let u₂ : Fin t → ℤ := fun i ↦ (f₂ i.succ).x
      let v₂ : Fin t → ℤ := fun i ↦ (f₂ i.succ).y
      have hB₁ : B (fun i ↦ (f₁ i).x) (fun i ↦ (f₁ i).y) = L u₁ v₁ + Q u₁ v₁ := by
        rw [hB_split]; congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [α, β, u₁, v₁]; ring
      have hB₂ : B (fun i ↦ (f₂ i).x) (fun i ↦ (f₂ i).y) = Q u₂ v₂ := by
        rw [hB_split, hx₂0, hy₂0]; simp [u₂, v₂]
      obtain ⟨u, v, q, hq⟩ := solve_congr_nat α β γ u₁ v₁ u₂ v₂ m hm_pos
      let f : Fin (t + 1) → HeisenbergGroup ℤ :=
        Fin.cons ⟨(f₁ 0).x, (f₁ 0).y, (f₁ 0).z + (f₂ 0).z - q⟩ (fun i ↦ ⟨u i, v i, 0⟩)
      have hB_f : B (fun i ↦ (f i).x) (fun i ↦ (f i).y) = L u v + Q u v := by
        rw [hB_split]; congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [f, Fin.cons_zero, Fin.cons_succ, α, β]; ring
      refine ⟨f, ?_⟩
      rw [heval f, ← hf₁, ← hf₂]
      ext
      · simp [f, hx₂0]
      · simp [f, hy₂0]
      · simp only [HeisenbergGroup.mul_z, f, Fin.cons_zero, hB_f, hB₁, hB₂]
        change (m : ℤ) * ((f₁ 0).z + (f₂ 0).z - q) +
            (m.choose 2 : ℤ) * ((f₁ 0).x * (f₁ 0).y) + (L u v + Q u v) =
          (m : ℤ) * (f₁ 0).z + (m.choose 2 : ℤ) * ((f₁ 0).x * (f₁ 0).y) + (L u₁ v₁ + Q u₁ v₁) +
            ((m : ℤ) * (f₂ 0).z + (m.choose 2 : ℤ) * ((f₂ 0).x * (f₂ 0).y) + Q u₂ v₂) +
            (m : ℤ) * (f₁ 0).x * ((m : ℤ) * (f₂ 0).y)
        rw [hx₂0, hy₂0]; linarith

end FreeNilpotentAndIntWords

end FreeGroup
