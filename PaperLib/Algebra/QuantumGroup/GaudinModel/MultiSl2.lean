/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Lie.Pi.Basic
public import TauCeti.Algebra.Lie.Pi.Ideals
public import TauCeti.Algebra.Lie.Pi.Subdirect
public import TauCeti.Algebra.Lie.Sl2.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
public import TauCeti.Algebra.Lie.UniversalEnveloping.Prod

import Mathlib.Tactic.NoncommRing

/-!
# Multi-Site $\mathfrak{sl}_2$ Universal Enveloping Algebra

This module develops the multi-site $\mathfrak{sl}_2$ universal enveloping algebra
$U(\mathfrak{sl}_2^{\oplus \iota})$:

* `GaudinModel.MultiSl2UEA`, `GaudinModel.multiSl2UEASuccEquiv`: universal enveloping algebra
  $U(\mathfrak{sl}_2^{\oplus \iota})$ and its recursive tensor-product decomposition.
* `GaudinModel.sl2Z`, `GaudinModel.sl2Plus`, `GaudinModel.sl2Minus`: site spin generators
  $S^z_j, S^+_j, S^-_j$ with exact commutation relations (`GaudinModel.sl2Z_mul_sl2Plus_sub`,
  `GaudinModel.sl2Z_mul_sl2Minus_sub`, `GaudinModel.sl2Plus_mul_sl2Minus_sub`, and cross-site
  commutativity).
* `GaudinModel.liftMultiSl2`: universal property lifting site-commuting $\mathfrak{sl}_2$ triples
  in an associative algebra to `MultiSl2UEA K ι →ₐ[K] A`.
* `GaudinModel.casimir`, `GaudinModel.commute_casimir`: local quadratic Casimir elements
  $C_j = 2(S^z_j)^2 + S^+_j S^-_j + S^-_j S^+_j$ and centrality in `MultiSl2UEA K ι`.

## References

* Jon Links, *The Yang-Baxter paradox*, arXiv:2105.02437 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct

namespace GaudinModel

section MultiSl2

/-- Multi-site $\mathfrak{sl}_2$ universal enveloping algebra
$U(\mathfrak{sl}_2^{\oplus \iota}) = U(\iota \to \mathfrak{sl}_2(K))$. -/
abbrev MultiSl2UEA (K ι : Type*) [CommRing K] :=
  UniversalEnvelopingAlgebra K (ι → LieAlgebra.SpecialLinear.sl (Fin 2) K)

/-- Canonical tensor-product algebra isomorphism
$U(\mathfrak{sl}_2^{\oplus (L + 1)}) \simeq
U(\mathfrak{sl}_2) \otimes_K U(\mathfrak{sl}_2^{\oplus L})$. -/
noncomputable def multiSl2UEASuccEquiv (K : Type*) [CommRing K] (L : ℕ) :
    MultiSl2UEA K (Fin (L + 1)) ≃ₐ[K]
      UniversalEnvelopingAlgebra K (LieAlgebra.SpecialLinear.sl (Fin 2) K) ⊗[K]
        MultiSl2UEA K (Fin L) :=
  (TauCeti.UniversalEnvelopingAlgebra.mapEquiv K
    { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
      invFun := fun p ↦ Fin.cons p.1 p.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := rfl
      left_inv := fun f ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      right_inv := fun ⟨_, _⟩ ↦ by ext <;> rfl }).trans
    (TauCeti.UniversalEnvelopingAlgebra.prodEquivTensor K
      (LieAlgebra.SpecialLinear.sl (Fin 2) K) (Fin L → LieAlgebra.SpecialLinear.sl (Fin 2) K))

/-- Image of `UniversalEnvelopingAlgebra.ι K f` under `multiSl2UEASuccEquiv`. -/
theorem multiSl2UEASuccEquiv_ι (K : Type*) [CommRing K] (L : ℕ)
    (f : Fin (L + 1) → LieAlgebra.SpecialLinear.sl (Fin 2) K) :
    multiSl2UEASuccEquiv K L (UniversalEnvelopingAlgebra.ι K f) =
      UniversalEnvelopingAlgebra.ι K (f 0) ⊗ₜ[K] (1 : MultiSl2UEA K (Fin L)) +
        (1 : UniversalEnvelopingAlgebra K (LieAlgebra.SpecialLinear.sl (Fin 2) K)) ⊗ₜ[K]
          UniversalEnvelopingAlgebra.ι K (fun i ↦ f i.succ) := by
  rw [multiSl2UEASuccEquiv, AlgEquiv.trans_apply,
    TauCeti.UniversalEnvelopingAlgebra.mapEquiv_ι,
    TauCeti.UniversalEnvelopingAlgebra.prodEquivTensor_ι]; rfl

/-- Site-$j$ Cartan spin generator
$S^z_j = \frac{1}{2} h_j \in U(\mathfrak{sl}_2^{\oplus \iota})$. -/
noncomputable def sl2Z {K ι : Type*} [Field K] [DecidableEq ι] (j : ι) : MultiSl2UEA K ι :=
  (2 : K)⁻¹ • UniversalEnvelopingAlgebra.ι K (Pi.single j (TauCeti.slFinTwoBasis K 2))

/-- Site-$j$ raising generator $S^+_j = e_j \in U(\mathfrak{sl}_2^{\oplus \iota})$. -/
noncomputable def sl2Plus {K ι : Type*} [Field K] [DecidableEq ι] (j : ι) : MultiSl2UEA K ι :=
  UniversalEnvelopingAlgebra.ι K (Pi.single j (TauCeti.slFinTwoBasis K 0))

/-- Site-$j$ lowering generator $S^-_j = f_j \in U(\mathfrak{sl}_2^{\oplus \iota})$. -/
noncomputable def sl2Minus {K ι : Type*} [Field K] [DecidableEq ι] (j : ι) : MultiSl2UEA K ι :=
  UniversalEnvelopingAlgebra.ι K (Pi.single j (TauCeti.slFinTwoBasis K 1))

/-- Definitional equality for `GaudinModel.sl2Z`. -/
theorem sl2Z_def {K ι : Type*} [Field K] [DecidableEq ι] (j : ι) :
    sl2Z (K := K) j =
      (2 : K)⁻¹ • UniversalEnvelopingAlgebra.ι K (Pi.single j (TauCeti.slFinTwoBasis K 2)) := by
  rfl

/-- Definitional equality for `GaudinModel.sl2Plus`. -/
theorem sl2Plus_def {K ι : Type*} [Field K] [DecidableEq ι] (j : ι) :
    sl2Plus (K := K) j =
      UniversalEnvelopingAlgebra.ι K (Pi.single j (TauCeti.slFinTwoBasis K 0)) := by rfl

/-- Definitional equality for `GaudinModel.sl2Minus`. -/
theorem sl2Minus_def {K ι : Type*} [Field K] [DecidableEq ι] (j : ι) :
    sl2Minus (K := K) j =
      UniversalEnvelopingAlgebra.ι K (Pi.single j (TauCeti.slFinTwoBasis K 1)) := by rfl

section Sl2Relations

variable {K ι : Type*} [Field K] [DecidableEq ι]

/-- Cartan generators at any two sites commute. -/
theorem commute_sl2Z (j k : ι) : Commute (sl2Z (K := K) j) (sl2Z k) := by
  by_cases hjk : j = k
  · subst hjk; exact Commute.refl _
  · exact (TauCeti.UniversalEnvelopingAlgebra.commute_of_lie_eq_zero (AlgHom.id K _)
      (LieAlgebra.Pi.lie_single_single_of_ne hjk _ _)).smul_left _ |>.smul_right _

/-- Raising generators at any two sites commute. -/
theorem commute_sl2Plus (j k : ι) : Commute (sl2Plus (K := K) j) (sl2Plus k) := by
  by_cases hjk : j = k
  · subst hjk; exact Commute.refl _
  · exact TauCeti.UniversalEnvelopingAlgebra.commute_of_lie_eq_zero (AlgHom.id K _)
      (LieAlgebra.Pi.lie_single_single_of_ne hjk _ _)

/-- Lowering generators at any two sites commute. -/
theorem commute_sl2Minus (j k : ι) : Commute (sl2Minus (K := K) j) (sl2Minus k) := by
  by_cases hjk : j = k
  · subst hjk; exact Commute.refl _
  · exact TauCeti.UniversalEnvelopingAlgebra.commute_of_lie_eq_zero (AlgHom.id K _)
      (LieAlgebra.Pi.lie_single_single_of_ne hjk _ _)

private theorem ι_pi_single_mul_sub {L : Type*} [LieRing L] [LieAlgebra K L]
    (j k : ι) (x y : L) :
    UniversalEnvelopingAlgebra.ι K (Pi.single (M := fun _ ↦ L) j x) *
      UniversalEnvelopingAlgebra.ι K (Pi.single (M := fun _ ↦ L) k y) -
    UniversalEnvelopingAlgebra.ι K (Pi.single (M := fun _ ↦ L) k y) *
      UniversalEnvelopingAlgebra.ι K (Pi.single (M := fun _ ↦ L) j x) =
      if j = k then UniversalEnvelopingAlgebra.ι K (Pi.single (M := fun _ ↦ L) j ⁅x, y⁆)
      else 0 := by
  have hcomm :
      UniversalEnvelopingAlgebra.ι K (Pi.single (M := fun _ ↦ L) j x) *
        UniversalEnvelopingAlgebra.ι K (Pi.single (M := fun _ ↦ L) k y) -
      UniversalEnvelopingAlgebra.ι K (Pi.single (M := fun _ ↦ L) k y) *
        UniversalEnvelopingAlgebra.ι K (Pi.single (M := fun _ ↦ L) j x) =
      UniversalEnvelopingAlgebra.ι K
        ⁅Pi.single (M := fun _ ↦ L) j x, Pi.single (M := fun _ ↦ L) k y⁆ := by
    simpa only [AlgHom.id_apply] using
      TauCeti.UniversalEnvelopingAlgebra.mul_sub_mul_eq_map_ι_lie
        (AlgHom.id K _) (Pi.single (M := fun _ ↦ L) j x) (Pi.single (M := fun _ ↦ L) k y)
  rw [hcomm]
  by_cases hjk : j = k
  · subst hjk
    have hself : ⁅Pi.single (M := fun _ ↦ L) j x, Pi.single (M := fun _ ↦ L) j y⁆ =
        Pi.single (M := fun _ ↦ L) j ⁅x, y⁆ := by
      ext r; by_cases hr : r = j
      · subst hr; simp
      · simp [Pi.single_eq_of_ne hr]
    simp only [↓reduceIte, hself]
  · simp only [hjk, ↓reduceIte, LieAlgebra.Pi.lie_single_single_of_ne hjk, map_zero]

variable [NeZero (2 : K)]

/-- Commutation relation $[S^z_j, S^+_k] = \delta_{jk} S^+_k$ in `MultiSl2UEA K ι`. -/
theorem sl2Z_mul_sl2Plus_sub (j k : ι) :
    sl2Z (K := K) j * sl2Plus k - sl2Plus k * sl2Z j = if j = k then sl2Plus k else 0 := by
  simp only [sl2Z_def, sl2Plus_def, smul_mul_assoc, mul_smul_comm, ← smul_sub, ι_pi_single_mul_sub]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, TauCeti.lie_slFinTwoBasis_two_zero, Pi.single_smul,
      map_smul, smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : K) ≠ 0), one_smul]
  · simp only [hjk, ↓reduceIte, smul_zero]

/-- Commutation relation $[S^z_j, S^-_k] = -\delta_{jk} S^-_k$ in `MultiSl2UEA K ι`. -/
theorem sl2Z_mul_sl2Minus_sub (j k : ι) :
    sl2Z (K := K) j * sl2Minus k - sl2Minus k * sl2Z j = if j = k then -sl2Minus k else 0 := by
  simp only [sl2Z_def, sl2Minus_def, smul_mul_assoc, mul_smul_comm, ← smul_sub, ι_pi_single_mul_sub]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, TauCeti.lie_slFinTwoBasis_two_one, Pi.single_neg,
      Pi.single_smul, map_neg, map_smul, smul_neg, smul_smul,
      inv_mul_cancel₀ (two_ne_zero : (2 : K) ≠ 0), one_smul]
  · simp only [hjk, ↓reduceIte, smul_zero]

/-- Commutation relation $[S^+_j, S^-_k] = 2\delta_{jk} S^z_k$ in `MultiSl2UEA K ι`. -/
theorem sl2Plus_mul_sl2Minus_sub (j k : ι) :
    sl2Plus (K := K) j * sl2Minus k - sl2Minus k * sl2Plus j =
      if j = k then 2 • sl2Z k else 0 := by
  simp only [sl2Plus_def, sl2Minus_def, sl2Z_def, ι_pi_single_mul_sub]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, TauCeti.lie_slFinTwoBasis_zero_one,
      ← Nat.cast_smul_eq_nsmul K 2, Nat.cast_ofNat, smul_smul,
      mul_inv_cancel₀ (two_ne_zero : (2 : K) ≠ 0), one_smul]
  · simp only [hjk, ↓reduceIte]

/-- On-site relation $S^z_j S^+_j = S^+_j S^z_j + S^+_j$. -/
theorem sl2Z_mul_sl2Plus_self (j : ι) :
    sl2Z (K := K) j * sl2Plus j = sl2Plus j * sl2Z j + sl2Plus j := by
  have h := sl2Z_mul_sl2Plus_sub (K := K) j j; simp only [↓reduceIte] at h
  exact eq_add_of_sub_eq' h

/-- On-site relation $S^z_j S^-_j = S^-_j S^z_j - S^-_j$. -/
theorem sl2Z_mul_sl2Minus_self (j : ι) :
    sl2Z (K := K) j * sl2Minus j = sl2Minus j * sl2Z j - sl2Minus j := by
  have h := sl2Z_mul_sl2Minus_sub (K := K) j j; simp only [↓reduceIte] at h
  exact (sub_eq_iff_eq_add'.mp h).trans (sub_eq_add_neg _ _).symm

/-- On-site relation $S^-_j S^+_j = S^+_j S^-_j - 2 S^z_j$. -/
theorem sl2Minus_mul_sl2Plus_self (j : ι) :
    sl2Minus (K := K) j * sl2Plus j = sl2Plus j * sl2Minus j - (2 : K) • sl2Z j := by
  have h := sl2Plus_mul_sl2Minus_sub (K := K) j j
  simp only [↓reduceIte, ← Nat.cast_smul_eq_nsmul K 2, Nat.cast_ofNat] at h; rw [← h]; noncomm_ring

/-- Distinct sites $j \neq k$ satisfy $[S^z_j, S^+_k] = 0$. -/
theorem commute_sl2Z_sl2Plus_of_ne {j k : ι} (hjk : j ≠ k) :
    Commute (sl2Z (K := K) j) (sl2Plus k) := by
  have h := sl2Z_mul_sl2Plus_sub (K := K) j k; simp only [hjk, ↓reduceIte] at h
  exact sub_eq_zero.mp h

/-- Distinct sites $j \neq k$ satisfy $[S^z_j, S^-_k] = 0$. -/
theorem commute_sl2Z_sl2Minus_of_ne {j k : ι} (hjk : j ≠ k) :
    Commute (sl2Z (K := K) j) (sl2Minus k) := by
  have h := sl2Z_mul_sl2Minus_sub (K := K) j k; simp only [hjk, ↓reduceIte] at h
  exact sub_eq_zero.mp h

/-- Distinct sites $j \neq k$ satisfy $[S^+_j, S^-_k] = 0$. -/
theorem commute_sl2Plus_sl2Minus_of_ne {j k : ι} (hjk : j ≠ k) :
    Commute (sl2Plus (K := K) j) (sl2Minus k) := by
  have h := sl2Plus_mul_sl2Minus_sub (K := K) j k; simp only [hjk, ↓reduceIte] at h
  exact sub_eq_zero.mp h

/-- Distinct sites $j \neq k$ satisfy $[S^+_j, S^z_k] = 0$. -/
theorem commute_sl2Plus_sl2Z_of_ne {j k : ι} (hjk : j ≠ k) :
    Commute (sl2Plus (K := K) j) (sl2Z k) := (commute_sl2Z_sl2Plus_of_ne hjk.symm).symm

/-- Distinct sites $j \neq k$ satisfy $[S^-_j, S^z_k] = 0$. -/
theorem commute_sl2Minus_sl2Z_of_ne {j k : ι} (hjk : j ≠ k) :
    Commute (sl2Minus (K := K) j) (sl2Z k) := (commute_sl2Z_sl2Minus_of_ne hjk.symm).symm

/-- Distinct sites $j \neq k$ satisfy $[S^-_j, S^+_k] = 0$. -/
theorem commute_sl2Minus_sl2Plus_of_ne {j k : ι} (hjk : j ≠ k) :
    Commute (sl2Minus (K := K) j) (sl2Plus k) := (commute_sl2Plus_sl2Minus_of_ne hjk.symm).symm

end Sl2Relations

section UniversalProperty

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

private noncomputable def siteSl2LieHom {K A : Type*} [Field K]
    [Ring A] [Algebra K A] (sz sp sm : A)
    (hzp : sz * sp - sp * sz = sp) (hzm : sz * sm - sm * sz = -sm)
    (hpm : sp * sm - sm * sp = 2 • sz) : LieAlgebra.SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ A :=
  TauCeti.lieHomOfSl2Basis (TauCeti.slFinTwoBasis K)
    (TauCeti.lie_slFinTwoBasis_zero_one K) (TauCeti.lie_slFinTwoBasis_two_zero K)
    (TauCeti.lie_slFinTwoBasis_two_one K) sp sm ((2 : K) • sz)
    (by rw [LieRing.of_associative_ring_bracket, hpm, ← Nat.cast_smul_eq_nsmul K 2, Nat.cast_ofNat])
    (by rw [LieRing.of_associative_ring_bracket, smul_mul_assoc, mul_smul_comm, ← smul_sub, hzp])
    (by
      rw [LieRing.of_associative_ring_bracket, smul_mul_assoc, mul_smul_comm, ← smul_sub, hzm,
        smul_neg])

private theorem siteSl2LieHom_commute {K A : Type*} [Field K]
    [Ring A] [Algebra K A] {sz₁ sp₁ sm₁ sz₂ sp₂ sm₂ : A}
    (hzp₁ : sz₁ * sp₁ - sp₁ * sz₁ = sp₁) (hzm₁ : sz₁ * sm₁ - sm₁ * sz₁ = -sm₁)
    (hpm₁ : sp₁ * sm₁ - sm₁ * sp₁ = 2 • sz₁)
    (hzp₂ : sz₂ * sp₂ - sp₂ * sz₂ = sp₂) (hzm₂ : sz₂ * sm₂ - sm₂ * sz₂ = -sm₂)
    (hpm₂ : sp₂ * sm₂ - sm₂ * sp₂ = 2 • sz₂)
    (hzz : Commute sz₁ sz₂) (hzp : Commute sz₁ sp₂) (hzm : Commute sz₁ sm₂)
    (hpz : Commute sp₁ sz₂) (hpp : Commute sp₁ sp₂) (hpm : Commute sp₁ sm₂)
    (hmz : Commute sm₁ sz₂) (hmp : Commute sm₁ sp₂) (hmm : Commute sm₁ sm₂)
    (u v : LieAlgebra.SpecialLinear.sl (Fin 2) K) :
    Commute (siteSl2LieHom sz₁ sp₁ sm₁ hzp₁ hzm₁ hpm₁ u)
      (siteSl2LieHom sz₂ sp₂ sm₂ hzp₂ hzm₂ hpm₂ v) := by
  have hexp : ∀ w : LieAlgebra.SpecialLinear.sl (Fin 2) K,
      w = w.val 0 1 • TauCeti.slFinTwoBasis K 0 +
        w.val 1 0 • TauCeti.slFinTwoBasis K 1 + w.val 0 0 • TauCeti.slFinTwoBasis K 2 := fun w ↦ by
    simpa [TauCeti.slFinTwoBasis_zero, TauCeti.slFinTwoBasis_one, TauCeti.slFinTwoBasis_two]
      using TauCeti.eq_smul_single_add_smul_single_add_smul_singleSubSingle w zero_ne_one
  have hb : ∀ (sz sp sm : A) (hzp' : sz * sp - sp * sz = sp) (hzm' : sz * sm - sm * sz = -sm)
      (hpm' : sp * sm - sm * sp = 2 • sz) (i : Fin 3),
      siteSl2LieHom sz sp sm hzp' hzm' hpm' (TauCeti.slFinTwoBasis K i) =
        ![sp, sm, (2 : K) • sz] i := fun sz sp sm hzp' hzm' hpm' i ↦ by
    simpa [siteSl2LieHom] using
      TauCeti.lieHomOfSl2Basis_apply (TauCeti.slFinTwoBasis K) _ _ _ sp sm ((2 : K) • sz) _ _ _ i
  rw [hexp u, hexp v]
  simp only [map_add, map_smul, hb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have hp : Commute sp₁ (v.val 0 1 • sp₂ + v.val 1 0 • sm₂ + v.val 0 0 • ((2 : K) • sz₂)) :=
    ((hpp.smul_right _).add_right (hpm.smul_right _)).add_right
      ((hpz.smul_right (2 : K)).smul_right _)
  have hm : Commute sm₁ (v.val 0 1 • sp₂ + v.val 1 0 • sm₂ + v.val 0 0 • ((2 : K) • sz₂)) :=
    ((hmp.smul_right _).add_right (hmm.smul_right _)).add_right
      ((hmz.smul_right (2 : K)).smul_right _)
  have hz : Commute ((2 : K) • sz₁)
      (v.val 0 1 • sp₂ + v.val 1 0 • sm₂ + v.val 0 0 • ((2 : K) • sz₂)) :=
    (((hzp.smul_right _).add_right (hzm.smul_right _)).add_right
      ((hzz.smul_right (2 : K)).smul_right _)).smul_left (2 : K)
  exact ((hp.smul_left _).add_left (hm.smul_left _)).add_left (hz.smul_left _)

/-- **Universal property of `MultiSl2UEA K ι`**: any site-commuting family of $\mathfrak{sl}_2$
triplets $(S^z_j, S^+_j, S^-_j)$ in an associative $K$-algebra $A$ lifts uniquely to a $K$-algebra
homomorphism `MultiSl2UEA K ι →ₐ[K] A`. -/
noncomputable def liftMultiSl2 {K ι A : Type*} [Field K]
    [Fintype ι] [Ring A] [Algebra K A]
    (sz sp sm : ι → A)
    (hzp : ∀ j, sz j * sp j - sp j * sz j = sp j)
    (hzm : ∀ j, sz j * sm j - sm j * sz j = -sm j)
    (hpm : ∀ j, sp j * sm j - sm j * sp j = 2 • sz j)
    (hzz : ∀ j k, j ≠ k → Commute (sz j) (sz k))
    (hzp_ne : ∀ j k, j ≠ k → Commute (sz j) (sp k))
    (hzm_ne : ∀ j k, j ≠ k → Commute (sz j) (sm k))
    (hpp : ∀ j k, j ≠ k → Commute (sp j) (sp k))
    (hpm_ne : ∀ j k, j ≠ k → Commute (sp j) (sm k))
    (hmm : ∀ j k, j ≠ k → Commute (sm j) (sm k)) :
    MultiSl2UEA K ι →ₐ[K] A :=
  UniversalEnvelopingAlgebra.lift K
    { toFun := fun x ↦ ∑ j : ι, siteSl2LieHom (sz j) (sp j) (sm j) (hzp j) (hzm j) (hpm j) (x j)
      map_add' := fun x y ↦ by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ map_smul _ c (x j)
      map_lie' := fun {x y} ↦ by
        rw [LieRing.of_associative_ring_bracket, Finset.sum_mul, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
        · rw [← LieRing.of_associative_ring_bracket, ← LieHom.map_lie]; rfl
        · intro k _ hkj
          have hc := siteSl2LieHom_commute (hzp j) (hzm j) (hpm j) (hzp k) (hzm k) (hpm k)
            (hzz j k hkj.symm) (hzp_ne j k hkj.symm) (hzm_ne j k hkj.symm)
            (hzp_ne k j hkj).symm (hpp j k hkj.symm) (hpm_ne j k hkj.symm)
            (hzm_ne k j hkj).symm (hpm_ne k j hkj).symm (hmm j k hkj.symm) (x j) (y k)
          exact sub_eq_zero.mpr hc.eq
        · intro hj; exact (hj (Finset.mem_univ _)).elim }

section LiftSimp

variable {K ι A : Type*} [Field K] [NeZero (2 : K)] [Fintype ι] [DecidableEq ι]
  [Ring A] [Algebra K A] (sz sp sm : ι → A)
  (hzp : ∀ j, sz j * sp j - sp j * sz j = sp j)
  (hzm : ∀ j, sz j * sm j - sm j * sz j = -sm j)
  (hpm : ∀ j, sp j * sm j - sm j * sp j = 2 • sz j)
  (hzz : ∀ j k, j ≠ k → Commute (sz j) (sz k))
  (hzp_ne : ∀ j k, j ≠ k → Commute (sz j) (sp k))
  (hzm_ne : ∀ j k, j ≠ k → Commute (sz j) (sm k))
  (hpp : ∀ j k, j ≠ k → Commute (sp j) (sp k))
  (hpm_ne : ∀ j k, j ≠ k → Commute (sp j) (sm k))
  (hmm : ∀ j k, j ≠ k → Commute (sm j) (sm k))

omit [NeZero (2 : K)] in
private theorem liftMultiSl2_ι_single (j : ι) (i : Fin 3) :
    liftMultiSl2 sz sp sm hzp hzm hpm hzz hzp_ne hzm_ne hpp hpm_ne hmm
      (UniversalEnvelopingAlgebra.ι K (Pi.single j (TauCeti.slFinTwoBasis K i))) =
      ![sp j, sm j, (2 : K) • sz j] i := by
  rw [liftMultiSl2, UniversalEnvelopingAlgebra.lift_ι_apply]
  simp only [LieHom.coe_mk]
  rw [Finset.sum_eq_single j]
  · simp only [Pi.single_eq_same, siteSl2LieHom]
    exact TauCeti.lieHomOfSl2Basis_apply (TauCeti.slFinTwoBasis K) _ _ _ _ _ _ _ _ _ i
  · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
  · intro hj; exact (hj (Finset.mem_univ _)).elim

omit [NeZero (2 : K)] in
@[simp] theorem liftMultiSl2_sl2Plus (j : ι) :
    liftMultiSl2 sz sp sm hzp hzm hpm hzz hzp_ne hzm_ne hpp hpm_ne hmm
      (sl2Plus (K := K) j) = sp j := by
  rw [sl2Plus_def, liftMultiSl2_ι_single]; rfl

omit [NeZero (2 : K)] in
@[simp] theorem liftMultiSl2_sl2Minus (j : ι) :
    liftMultiSl2 sz sp sm hzp hzm hpm hzz hzp_ne hzm_ne hpp hpm_ne hmm
      (sl2Minus (K := K) j) = sm j := by
  rw [sl2Minus_def, liftMultiSl2_ι_single]; rfl

@[simp] theorem liftMultiSl2_sl2Z (j : ι) :
    liftMultiSl2 sz sp sm hzp hzm hpm hzz hzp_ne hzm_ne hpp hpm_ne hmm
      (sl2Z (K := K) j) = sz j := by
  rw [sl2Z_def, map_smul, liftMultiSl2_ι_single]
  exact inv_smul_smul₀ (two_ne_zero : (2 : K) ≠ 0) (sz j)

end LiftSimp

end UniversalProperty

section Casimir

variable {R : Type*} [Ring R]

private def rcomm (x y : R) : R := x * y - y * x

private theorem rcomm_eq_zero_iff (x y : R) : rcomm x y = 0 ↔ Commute x y := sub_eq_zero

private theorem rcomm_add_left (x y z : R) : rcomm (x + y) z = rcomm x z + rcomm y z := by
  dsimp [rcomm]; noncomm_ring

private theorem rcomm_skew (x y : R) : rcomm x y = -rcomm y x := by dsimp [rcomm]; abel

private theorem rcomm_mul_left_leibniz (a b c : R) :
    rcomm (a * b) c = a * rcomm b c + rcomm a c * b := by dsimp [rcomm]; noncomm_ring

private theorem rcomm_of_commute {x y : R} (h : Commute x y) : rcomm x y = 0 := sub_eq_zero.mpr h.eq

private theorem rcomm_factor_left {a b c : R} (ha : Commute a c) :
    rcomm (a * b) c = a * rcomm b c := by
  rw [rcomm_mul_left_leibniz, rcomm_of_commute ha, zero_mul, add_zero]

private theorem rcomm_factor_right {a b c : R} (hb : Commute b c) :
    rcomm (a * b) c = rcomm a c * b := by
  rw [rcomm_mul_left_leibniz, rcomm_of_commute hb, mul_zero, zero_add]

variable {K ι : Type*} [Field K] [DecidableEq ι]

/-- Site-$j$ quadratic Casimir element
$C_j = 2 (S^z_j)^2 + S^+_j S^-_j + S^-_j S^+_j \in U(\mathfrak{sl}_2^{\oplus \iota})$. -/
noncomputable def casimir (j : ι) : MultiSl2UEA K ι :=
  2 * (sl2Z j) ^ 2 + sl2Plus j * sl2Minus j + sl2Minus j * sl2Plus j

/-- Definitional equality for `GaudinModel.casimir`. -/
theorem casimir_def (j : ι) :
    casimir (K := K) j =
      2 * (sl2Z j) ^ 2 + sl2Plus j * sl2Minus j + sl2Minus j * sl2Plus j := by rfl

variable [NeZero (2 : K)]

private theorem commute_casimir_sl2Plus (j : ι) : Commute (casimir (K := K) j) (sl2Plus j) := by
  rw [← rcomm_eq_zero_iff, casimir_def, two_mul, sq]
  have hzp : rcomm (sl2Z (K := K) j) (sl2Plus j) = sl2Plus j := by
    have h := sl2Z_mul_sl2Plus_sub (K := K) j j; simp only [↓reduceIte] at h; exact h
  have hmp : rcomm (sl2Minus (K := K) j) (sl2Plus j) = -(sl2Z j + sl2Z j) := by
    rw [rcomm_skew, neg_inj]
    have h := sl2Plus_mul_sl2Minus_sub (K := K) j j; simp only [↓reduceIte, two_smul] at h; exact h
  rw [rcomm_add_left, rcomm_add_left, rcomm_add_left, rcomm_mul_left_leibniz (sl2Z j), hzp,
    rcomm_factor_left (Commute.refl _), hmp, rcomm_factor_right (Commute.refl _), hmp]
  noncomm_ring

private theorem commute_casimir_sl2Minus (j : ι) : Commute (casimir (K := K) j) (sl2Minus j) := by
  rw [← rcomm_eq_zero_iff, casimir_def, two_mul, sq]
  have hzm : rcomm (sl2Z (K := K) j) (sl2Minus j) = -sl2Minus j := by
    have h := sl2Z_mul_sl2Minus_sub (K := K) j j; simp only [↓reduceIte] at h; exact h
  have hpm : rcomm (sl2Plus (K := K) j) (sl2Minus j) = sl2Z j + sl2Z j := by
    have h := sl2Plus_mul_sl2Minus_sub (K := K) j j; simp only [↓reduceIte, two_smul] at h; exact h
  rw [rcomm_add_left, rcomm_add_left, rcomm_add_left, rcomm_mul_left_leibniz (sl2Z j), hzm,
    rcomm_factor_right (Commute.refl _), hpm, rcomm_factor_left (Commute.refl _), hpm]
  noncomm_ring

private theorem commute_casimir_sl2Z (j : ι) : Commute (casimir (K := K) j) (sl2Z j) := by
  have hpm := sl2Plus_mul_sl2Minus_sub (K := K) j j
  simp only [↓reduceIte, ← Nat.cast_smul_eq_nsmul K 2, Nat.cast_ofNat] at hpm
  have h1 : Commute (casimir (K := K) j) ((2 : K) • sl2Z j) := by
    rw [← hpm]
    exact (commute_casimir_sl2Plus j).mul_right (commute_casimir_sl2Minus j) |>.sub_right
      ((commute_casimir_sl2Minus j).mul_right (commute_casimir_sl2Plus j))
  simpa only [inv_smul_smul₀ (two_ne_zero : (2 : K) ≠ 0)] using h1.smul_right (2 : K)⁻¹

/-- **Centrality of local Casimir elements**: `casimir j` commutes with every element of
`MultiSl2UEA K ι`. -/
theorem commute_casimir (j : ι) (x : MultiSl2UEA K ι) : Commute (casimir (K := K) j) x := by
  induction x using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι y =>
      have hy : y = Pi.single j (y j) + Function.update y j 0 := by
        ext k; by_cases hkj : k = j
        · subst hkj; simp
        · simp [Pi.single_eq_of_ne hkj, Function.update_of_ne hkj]
      rw [hy, map_add]; refine Commute.add_right ?_ ?_
      · have hyj : y j = (y j).val 0 1 • TauCeti.slFinTwoBasis K 0 +
            (y j).val 1 0 • TauCeti.slFinTwoBasis K 1 +
            (y j).val 0 0 • TauCeti.slFinTwoBasis K 2 := by
          simpa [TauCeti.slFinTwoBasis_zero, TauCeti.slFinTwoBasis_one, TauCeti.slFinTwoBasis_two]
            using TauCeti.eq_smul_single_add_smul_single_add_smul_singleSubSingle (y j) zero_ne_one
        have hsing : UniversalEnvelopingAlgebra.ι K (Pi.single j (y j)) =
            (y j).val 0 1 • sl2Plus (K := K) j + (y j).val 1 0 • sl2Minus (K := K) j +
              ((y j).val 0 0 * 2) • sl2Z (K := K) j := by
          nth_rw 1 [hyj]
          simp only [Pi.single_add, Pi.single_smul, map_add, map_smul, sl2Plus_def, sl2Minus_def,
            sl2Z_def]
          rw [smul_smul, mul_assoc, mul_inv_cancel₀ two_ne_zero, mul_one]
        rw [hsing]
        exact (((commute_casimir_sl2Plus j).smul_right _).add_right
          ((commute_casimir_sl2Minus j).smul_right _)).add_right
          ((commute_casimir_sl2Z j).smul_right _)
      · have horth : ∀ b : LieAlgebra.SpecialLinear.sl (Fin 2) K,
            Commute (UniversalEnvelopingAlgebra.ι K (Pi.single j b))
              (UniversalEnvelopingAlgebra.ι K (Function.update y j 0)) := fun b ↦ by
          refine TauCeti.UniversalEnvelopingAlgebra.commute_of_lie_eq_zero (AlgHom.id K _) ?_
          ext k; by_cases hkj : k = j
          · subst hkj; simp
          · simp [Pi.single_eq_of_ne hkj]
        have hz2 := ((horth (TauCeti.slFinTwoBasis K 2)).smul_left (2 : K)⁻¹).pow_left 2
        rw [casimir_def, two_mul ((sl2Z j) ^ 2)]
        exact ((hz2.add_left hz2).add_left ((horth (TauCeti.slFinTwoBasis K 0)).mul_left
          (horth (TauCeti.slFinTwoBasis K 1)))).add_left
          ((horth (TauCeti.slFinTwoBasis K 1)).mul_left (horth (TauCeti.slFinTwoBasis K 0)))
  | algebraMap r => exact Algebra.commute_algebraMap_right r (casimir (K := K) j)
  | add a b ha hb => exact ha.add_right hb
  | mul a b ha hb => exact ha.mul_right hb

end Casimir

end MultiSl2

end GaudinModel
