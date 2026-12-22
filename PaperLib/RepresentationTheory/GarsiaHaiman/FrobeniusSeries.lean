module

public import PaperLib.RepresentationTheory.GarsiaHaiman.Defs
public import PaperLib.RepresentationTheory.Symmetric.OuterInduction
public import TauCeti.Combinatorics.Young.HookLength.Basic
public import TauCeti.RepresentationTheory.BaseChange

import TauCeti.RepresentationTheory.CharacterTable.Pairing
import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic

/-!
# Bigraded Frobenius Series, Transformed Macdonald Polynomials, and the Bergeron–Garsia Conjecture

This module develops under standard Lean axioms the symmetric-function and combinatorial side of
the Garsia–Haiman theory of bivariate orbit harmonics:

1. **Bigraded Frobenius series of $\mathcal{H}_\mu$ (`YoungDiagram`)**:
   - `YoungDiagram.garsiaHaimanBidegreeFrobenius`: the degree-$|\mu|$ homogeneous symmetric
     function $\mathrm{ch}((\mathcal{H}_\mu)_{i, j} \otimes_{\mathbb{Q}} \mathbb{C})$ in
     `TauCeti.stableSymmetricSubmodule ℂ μ.card`, its vanishing past `(b(μ), b(μ'))`, its
     finite-alphabet power-sum cycle-type projection, and its Schur coordinates as complex Specht
     intertwining dimensions.
   - `YoungDiagram.garsiaHaimanKostkaPoly`, `YoungDiagram.garsiaHaimanFrobeniusEval`, and
     `YoungDiagram.garsiaHaimanFrobeniusSeries`: the $(t, q)$-generating bigraded Frobenius series
     $\mathrm{Frob}_{\mathcal{H}_\mu}(Z; t, q)$ evaluated in any $d$-variable alphabet, its
     explicit cycle-type and Schur expansions, its $Z$-variable permutation symmetry, and its
     alphabet-truncation compatibility under setting $z_d \mapsto 0$.
2. **Haglund's combinatorial transformed Macdonald series (`YoungDiagram`)**:
   - `YoungDiagram.haglundDes`, `YoungDiagram.haglundMaj`, `YoungDiagram.haglundAttackInvPairs`,
     and `YoungDiagram.haglundInv`: diagram-filling descents, major index, attacking inversion
     pairs, and reduced inversion statistic built directly on `YoungDiagram.legLength` and
     `YoungDiagram.armLength`.
   - `YoungDiagram.sum_armLength_le_card_haglundAttackInvPairs`: lower-set proof of the
     nonnegativity bound $\sum_{u \in \mathrm{Des}(\sigma)} \mathrm{arm}_\mu(u) \le
     |\mathrm{Inv}(\sigma)|$.
   - `YoungDiagram.transformedMacdonaldEval` and `YoungDiagram.transformedMacdonaldH`: Haglund's
     combinatorial transformed Macdonald series $\widetilde{H}_\mu(Z; t, q)$, alphabet-truncation
     stability under $z_d \mapsto 0$, and base-case proofs of
     $\mathrm{Frob}_{\mathcal{H}_\mu} = \widetilde{H}_\mu$ for $\mu = \bot$ ($n = 0$) and for
     every single-cell Young diagram ($n = 1$).
3. **The open Bergeron–Garsia $\frac{n!}{k}$ harmonic intersection conjecture (`YoungDiagram`)**:
   - `MvPolynomial.bivarCastEquiv` and `YoungDiagram.garsiaHaimanHarmonicOfCard`: canonical
     variable-index transport identifying $D_\mu$ inside `MvPolynomial (Fin n ⊕ Fin n) ℚ` whenever
     `μ.card = n`, preserving dimension and coinciding with `μ.garsiaHaimanHarmonic` for `rfl`.
   - `YoungDiagram.dvd_factorial_of_embedding_corners`: whenever a Young diagram of size $n + 1$
     admits $k \ge 1$ distinct removable corners, $k \mid n!$.
   - `YoungDiagram.BergeronGarsiaConjecture`: canonical `Prop` formulation of the open
     Bergeron–Garsia $\frac{n!}{k}$ conjecture (Bergeron–Garsia 1999), together with unfolding and
     exact-division equivalence lemmas.

## Main declarations

- `YoungDiagram.garsiaHaimanBidegreeFrobenius`, `YoungDiagram.garsiaHaimanKostkaPoly`,
  `YoungDiagram.garsiaHaimanFrobeniusEval`, `YoungDiagram.garsiaHaimanFrobeniusSeries`
- `YoungDiagram.haglundDes`, `YoungDiagram.haglundMaj`, `YoungDiagram.haglundAttackInvPairs`,
  `YoungDiagram.haglundInv`, `YoungDiagram.sum_armLength_le_card_haglundAttackInvPairs`,
  `YoungDiagram.transformedMacdonaldEval`, `YoungDiagram.transformedMacdonaldH`
- `YoungDiagram.garsiaHaimanFrobeniusSeries_bot`,
  `YoungDiagram.garsiaHaimanFrobeniusSeries_of_card_eq_one`
- `MvPolynomial.bivarCastEquiv`, `YoungDiagram.garsiaHaimanHarmonicOfCard`,
  `YoungDiagram.dvd_factorial_of_embedding_corners`, `YoungDiagram.BergeronGarsiaConjecture`

## References

* Sam Armon, *A proof of the $\frac{n!}{2}$ conjecture for hook shapes*, arXiv:2203.15146 (2022)
  (source licensed under CC BY 4.0).
-/

public section

namespace MvPolynomial

/-- Canonical `ℚ`-algebra isomorphism transporting bivariate polynomials along `h : m = n` via
`Equiv.sumCongr (finCongr h) (finCongr h)`. -/
noncomputable def bivarCastEquiv {m n : ℕ} (h : m = n) :
    MvPolynomial (Fin m ⊕ Fin m) ℚ ≃ₐ[ℚ] MvPolynomial (Fin n ⊕ Fin n) ℚ :=
  MvPolynomial.renameEquiv ℚ (Equiv.sumCongr (finCongr h) (finCongr h))

/-- Definitional expansion of `MvPolynomial.bivarCastEquiv`. -/
theorem bivarCastEquiv_def {m n : ℕ} (h : m = n) :
    bivarCastEquiv h = MvPolynomial.renameEquiv ℚ (Equiv.sumCongr (finCongr h) (finCongr h)) := by
  rfl

@[simp, grind =] theorem bivarCastEquiv_rfl {n : ℕ} :
    bivarCastEquiv (rfl : n = n) = AlgEquiv.refl := by
  simp [bivarCastEquiv_def]

@[simp, grind =] theorem bivarCastEquiv_apply_X_inl {m n : ℕ} (h : m = n) (i : Fin m) :
    bivarCastEquiv h (X (.inl i)) = X (.inl (finCongr h i)) := by
  simp [bivarCastEquiv_def]

@[simp, grind =] theorem bivarCastEquiv_apply_X_inr {m n : ℕ} (h : m = n) (i : Fin m) :
    bivarCastEquiv h (X (.inr i)) = X (.inr (finCongr h i)) := by
  simp [bivarCastEquiv_def]

end MvPolynomial

namespace YoungDiagram

open scoped TensorProduct

/-! ### 1. Bigraded Frobenius series of $\mathcal{H}_\mu$ -/

/-- Homogeneous degree-`μ.card` symmetric function
$\mathrm{ch}((\mathcal{H}_\mu)_{i, j} \otimes_{\mathbb{Q}} \mathbb{C})$ attached to the `(i, j)`
bigraded piece of the Garsia–Haiman module of `μ`. -/
noncomputable def garsiaHaimanBidegreeFrobenius (μ : YoungDiagram) (i j : ℕ) :
    TauCeti.stableSymmetricSubmodule ℂ μ.card :=
  TauCeti.stableFrobeniusCharacteristicHomogeneous μ.card
    (TauCeti.ClassFunction.ofCharacter
      (Representation.baseChange ℂ (μ.garsiaHaimanBidegreeRep i j)))

/-- Definitional expansion of `YoungDiagram.garsiaHaimanBidegreeFrobenius`. -/
theorem garsiaHaimanBidegreeFrobenius_def (μ : YoungDiagram) (i j : ℕ) :
    μ.garsiaHaimanBidegreeFrobenius i j =
      TauCeti.stableFrobeniusCharacteristicHomogeneous μ.card
        (TauCeti.ClassFunction.ofCharacter
          (Representation.baseChange ℂ (μ.garsiaHaimanBidegreeRep i j))) := by
  rfl

/-- `garsiaHaimanBidegreeFrobenius` coincides with applying the stable Frobenius characteristic to
the `ℚ → ℂ` scalar extension of the rational character of `μ.garsiaHaimanBidegreeRep i j`. -/
theorem garsiaHaimanBidegreeFrobenius_eq_map_character (μ : YoungDiagram) (i j : ℕ) :
    μ.garsiaHaimanBidegreeFrobenius i j =
      TauCeti.stableFrobeniusCharacteristicHomogeneous μ.card
        (TauCeti.ClassFunction.map (algebraMap ℚ ℂ)
          (TauCeti.ClassFunction.ofCharacter (μ.garsiaHaimanBidegreeRep i j))) := by
  rw [garsiaHaimanBidegreeFrobenius_def]
  congr 1
  ext σ
  simp [Representation.character_baseChange]

/-- Identification of `μ.garsiaHaimanBidegreeFrobenius i j` with the inverse stable projection of
`TauCeti.frobeniusCharacteristic` in `μ.card` variables. -/
theorem garsiaHaimanBidegreeFrobenius_eq_symm_frobeniusCharacteristic
    (μ : YoungDiagram) (i j : ℕ) :
    μ.garsiaHaimanBidegreeFrobenius i j =
      (TauCeti.stableSymmetricProjEquiv ℂ (le_refl μ.card)).symm
        (TauCeti.frobeniusCharacteristic (Fin μ.card) μ.card (by simp)
          (TauCeti.ClassFunction.ofCharacter
            (Representation.baseChange ℂ (μ.garsiaHaimanBidegreeRep i j)))) := by
  apply (TauCeti.stableSymmetricProjEquiv ℂ (le_refl μ.card)).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [TauCeti.stableSymmetricProjEquiv_apply, garsiaHaimanBidegreeFrobenius_def,
    TauCeti.coe_stableSymmetricProj_stableFrobeniusCharacteristicHomogeneous,
    TauCeti.frobeniusCharacteristicPoly_eq_frobeniusCharacteristic (Fin μ.card) (by simp)]

/-- Explicit cycle-type power-sum expansion of the projection of
`μ.garsiaHaimanBidegreeFrobenius i j` to `d` variables. -/
theorem coe_stableSymmetricProj_garsiaHaimanBidegreeFrobenius (μ : YoungDiagram) (i j d : ℕ) :
    (TauCeti.stableSymmetricProj ℂ μ.card d (μ.garsiaHaimanBidegreeFrobenius i j) :
        MvPolynomial (Fin d) ℂ) =
      (μ.card.factorial : ℂ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin μ.card),
          ((μ.garsiaHaimanBidegreeRep i j).character σ : ℂ) •
            MvPolynomial.psumPart (Fin d) ℂ σ.partition := by
  rw [garsiaHaimanBidegreeFrobenius_def,
    TauCeti.coe_stableSymmetricProj_stableFrobeniusCharacteristicHomogeneous,
    TauCeti.frobeniusCharacteristicPoly_apply]
  simp [Representation.character_baseChange]

/-- `μ.garsiaHaimanBidegreeFrobenius i j` vanishes whenever `μ.garsiaHaimanBidegX < i` or
`μ.garsiaHaimanBidegY < j`. -/
theorem garsiaHaimanBidegreeFrobenius_eq_zero_of_lt (μ : YoungDiagram) {i j : ℕ}
    (h : μ.garsiaHaimanBidegX < i ∨ μ.garsiaHaimanBidegY < j) :
    μ.garsiaHaimanBidegreeFrobenius i j = 0 := by
  have hbot : μ.garsiaHaimanBidegree i j = ⊥ := μ.garsiaHaimanBidegree_eq_bot_of_lt h
  have hsub : Subsingleton (μ.garsiaHaimanBidegree i j) :=
    ⟨fun x y ↦ Subtype.ext <| by
      have hx : (x : μ.GarsiaHaimanModule) ∈ (⊥ : Submodule ℚ μ.GarsiaHaimanModule) :=
        hbot ▸ x.property
      have hy : (y : μ.GarsiaHaimanModule) ∈ (⊥ : Submodule ℚ μ.GarsiaHaimanModule) :=
        hbot ▸ y.property
      simp only [Submodule.mem_bot] at hx hy
      rw [hx, hy]⟩
  have hcf : TauCeti.ClassFunction.ofCharacter
      (Representation.baseChange ℂ (μ.garsiaHaimanBidegreeRep i j)) = 0 := by
    ext σ
    rw [TauCeti.ClassFunction.ofCharacter_apply, Submodule.coe_zero, Pi.zero_apply,
      Representation.character_baseChange, Representation.character]
    have h0 : μ.garsiaHaimanBidegreeRep i j σ = 0 :=
      LinearMap.ext fun x ↦ hsub.elim _ _
    rw [h0, map_zero, map_zero]
  rw [garsiaHaimanBidegreeFrobenius_def, hcf, map_zero]

/-- `μ.garsiaHaimanBidegreeFrobenius i j = 0` when `μ.garsiaHaimanBidegX < i`. -/
theorem garsiaHaimanBidegreeFrobenius_eq_zero_of_bidegX_lt (μ : YoungDiagram) {i j : ℕ}
    (hi : μ.garsiaHaimanBidegX < i) : μ.garsiaHaimanBidegreeFrobenius i j = 0 :=
  μ.garsiaHaimanBidegreeFrobenius_eq_zero_of_lt (Or.inl hi)

/-- `μ.garsiaHaimanBidegreeFrobenius i j = 0` when `μ.garsiaHaimanBidegY < j`. -/
theorem garsiaHaimanBidegreeFrobenius_eq_zero_of_bidegY_lt (μ : YoungDiagram) {i j : ℕ}
    (hj : μ.garsiaHaimanBidegY < j) : μ.garsiaHaimanBidegreeFrobenius i j = 0 :=
  μ.garsiaHaimanBidegreeFrobenius_eq_zero_of_lt (Or.inr hj)

/-- Each Schur-basis coordinate of `μ.garsiaHaimanBidegreeFrobenius i j` is the complex dimension
of the space of $\mathfrak{S}_{|\mu|}$-intertwiners from `spechtModuleℂ lam` into the complexified
bigraded piece `ℂ ⊗[ℚ] μ.garsiaHaimanBidegree i j`. -/
theorem stableSchurBasis_repr_garsiaHaimanBidegreeFrobenius (μ : YoungDiagram) (i j : ℕ)
    (lam : μ.card.Partition) :
    (TauCeti.stableSchurBasis ℂ μ.card).repr (μ.garsiaHaimanBidegreeFrobenius i j) lam =
      (Module.finrank ℂ
        (Representation.IntertwiningMap (TauCeti.spechtModuleℂ lam).ρ
          (Representation.baseChange ℂ (μ.garsiaHaimanBidegreeRep i j))) : ℂ) := by
  have hproj : TauCeti.stableSymmetricProj ℂ μ.card μ.card
      (μ.garsiaHaimanBidegreeFrobenius i j) =
      TauCeti.frobeniusCharacteristic (Fin μ.card) μ.card (by simp)
        (TauCeti.ClassFunction.ofCharacter
          (Representation.baseChange ℂ (μ.garsiaHaimanBidegreeRep i j))) := by
    apply Subtype.ext
    rw [garsiaHaimanBidegreeFrobenius_def,
      TauCeti.coe_stableSymmetricProj_stableFrobeniusCharacteristicHomogeneous,
      TauCeti.frobeniusCharacteristicPoly_eq_frobeniusCharacteristic (Fin μ.card) (by simp)]
  have hcard_ne : (Nat.card (Equiv.Perm (Fin μ.card)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := Equiv.Perm (Fin μ.card))).ne'
  let _ : Invertible (Nat.card (Equiv.Perm (Fin μ.card)) : ℂ) := invertibleOfNonzero hcard_ne
  rw [TauCeti.stableSchurBasis_repr_apply (le_refl μ.card), hproj,
    TauCeti.schurPolyBasis_repr_frobeniusCharacteristic,
    TauCeti.partitionEquivSchurIndex_apply,
    TauCeti.ClassFunction.characterPairing_symm,
    TauCeti.ClassFunction.characterPairing_ofCharacter_eq_finrank]

/-- Irreducible Schur expansion of `μ.garsiaHaimanBidegreeFrobenius i j` with nonnegative integer
multiplicities. -/
theorem garsiaHaimanBidegreeFrobenius_eq_sum_stableSchur (μ : YoungDiagram) (i j : ℕ) :
    μ.garsiaHaimanBidegreeFrobenius i j =
      ∑ lam : μ.card.Partition,
        Module.finrank ℂ
          (Representation.IntertwiningMap (TauCeti.spechtModuleℂ lam).ρ
            (Representation.baseChange ℂ (μ.garsiaHaimanBidegreeRep i j))) •
          TauCeti.stableSchur ℂ lam := by
  conv_lhs =>
    rw [← (TauCeti.stableSchurBasis ℂ μ.card).sum_repr (μ.garsiaHaimanBidegreeFrobenius i j)]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [stableSchurBasis_repr_garsiaHaimanBidegreeFrobenius, TauCeti.stableSchurBasis_apply,
    Nat.cast_smul_eq_nsmul]

/-- Representation-theoretic $(q, t)$-Kostka multiplicity polynomial in `MvPolynomial (Fin 2) ℕ`
(where `X 0` is $t$ and `X 1` is $q$), recording the bigraded multiplicities of the complex Specht
module $S^\lambda$ inside $\mathcal{H}_\mu \otimes_{\mathbb{Q}} \mathbb{C}$. -/
noncomputable def garsiaHaimanKostkaPoly (μ : YoungDiagram) (lam : μ.card.Partition) :
    MvPolynomial (Fin 2) ℕ :=
  ∑ i ∈ Finset.range (μ.garsiaHaimanBidegX + 1),
    ∑ j ∈ Finset.range (μ.garsiaHaimanBidegY + 1),
      MvPolynomial.C
        (Module.finrank ℂ
          (Representation.IntertwiningMap (TauCeti.spechtModuleℂ lam).ρ
            (Representation.baseChange ℂ (μ.garsiaHaimanBidegreeRep i j)))) *
        MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j

/-- Definitional expansion of `YoungDiagram.garsiaHaimanKostkaPoly`. -/
theorem garsiaHaimanKostkaPoly_def (μ : YoungDiagram) (lam : μ.card.Partition) :
    μ.garsiaHaimanKostkaPoly lam =
      ∑ i ∈ Finset.range (μ.garsiaHaimanBidegX + 1),
        ∑ j ∈ Finset.range (μ.garsiaHaimanBidegY + 1),
          MvPolynomial.C
            (Module.finrank ℂ
              (Representation.IntertwiningMap (TauCeti.spechtModuleℂ lam).ρ
                (Representation.baseChange ℂ (μ.garsiaHaimanBidegreeRep i j)))) *
            MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j := by
  rfl

/-- Bigraded Frobenius series $\mathrm{Frob}_{\mathcal{H}_\mu}(z_0, \dots, z_{d-1}; t, q)$ of
`μ.GarsiaHaimanModule` evaluated in $d$ alphabet variables (`X (.inr k)`) and bivariate parameters
`t = X (.inl 0)` and `q = X (.inl 1)`. -/
noncomputable def garsiaHaimanFrobeniusEval (μ : YoungDiagram) (d : ℕ) :
    MvPolynomial (Fin 2 ⊕ Fin d) ℂ :=
  ∑ i ∈ Finset.range (μ.garsiaHaimanBidegX + 1),
    ∑ j ∈ Finset.range (μ.garsiaHaimanBidegY + 1),
      MvPolynomial.X (.inl 0) ^ i * MvPolynomial.X (.inl 1) ^ j *
        MvPolynomial.rename Sum.inr
          ((TauCeti.stableSymmetricProj ℂ μ.card d
            (μ.garsiaHaimanBidegreeFrobenius i j) :
              TauCeti.symmetricHomogeneousSubmodule (Fin d) ℂ μ.card) :
            MvPolynomial (Fin d) ℂ)

/-- Definitional expansion of `YoungDiagram.garsiaHaimanFrobeniusEval`. -/
theorem garsiaHaimanFrobeniusEval_def (μ : YoungDiagram) (d : ℕ) :
    μ.garsiaHaimanFrobeniusEval d =
      ∑ i ∈ Finset.range (μ.garsiaHaimanBidegX + 1),
        ∑ j ∈ Finset.range (μ.garsiaHaimanBidegY + 1),
          MvPolynomial.X (.inl 0) ^ i * MvPolynomial.X (.inl 1) ^ j *
            MvPolynomial.rename Sum.inr
              ((TauCeti.stableSymmetricProj ℂ μ.card d
                (μ.garsiaHaimanBidegreeFrobenius i j) :
                  TauCeti.symmetricHomogeneousSubmodule (Fin d) ℂ μ.card) :
                MvPolynomial (Fin d) ℂ) := by
  rfl

/-- Bigraded Frobenius series $\mathrm{Frob}_{\mathcal{H}_\mu}(Z; t, q)$ as the compatible family
of $d$-variable evaluations `μ.garsiaHaimanFrobeniusEval d` over all `d : ℕ`. -/
noncomputable def garsiaHaimanFrobeniusSeries (μ : YoungDiagram) :
    ∀ d : ℕ, MvPolynomial (Fin 2 ⊕ Fin d) ℂ :=
  fun d ↦ μ.garsiaHaimanFrobeniusEval d

/-- Definitional expansion of `YoungDiagram.garsiaHaimanFrobeniusSeries`. -/
theorem garsiaHaimanFrobeniusSeries_def (μ : YoungDiagram) :
    μ.garsiaHaimanFrobeniusSeries = fun d ↦ μ.garsiaHaimanFrobeniusEval d := by
  rfl

@[simp, grind =] theorem garsiaHaimanFrobeniusSeries_apply (μ : YoungDiagram) (d : ℕ) :
    μ.garsiaHaimanFrobeniusSeries d = μ.garsiaHaimanFrobeniusEval d := by
  rfl

/-- Explicit character and cycle-type power-sum expansion of `μ.garsiaHaimanFrobeniusEval d`. -/
theorem garsiaHaimanFrobeniusEval_eq_sum_psumPart (μ : YoungDiagram) (d : ℕ) :
    μ.garsiaHaimanFrobeniusEval d =
      ∑ i ∈ Finset.range (μ.garsiaHaimanBidegX + 1),
        ∑ j ∈ Finset.range (μ.garsiaHaimanBidegY + 1),
          MvPolynomial.X (.inl 0) ^ i * MvPolynomial.X (.inl 1) ^ j *
            MvPolynomial.rename Sum.inr
              ((μ.card.factorial : ℂ)⁻¹ •
                ∑ σ : Equiv.Perm (Fin μ.card),
                  ((μ.garsiaHaimanBidegreeRep i j).character σ : ℂ) •
                    MvPolynomial.psumPart (Fin d) ℂ σ.partition) := by
  rw [garsiaHaimanFrobeniusEval_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coe_stableSymmetricProj_garsiaHaimanBidegreeFrobenius]

/-- Schur-basis expansion of `μ.garsiaHaimanFrobeniusEval d` with nonnegative integer
representation-multiplicity coefficients `μ.garsiaHaimanKostkaPoly lam`. -/
theorem garsiaHaimanFrobeniusEval_eq_sum_schurPoly (μ : YoungDiagram) (d : ℕ) :
    μ.garsiaHaimanFrobeniusEval d =
      ∑ lam : μ.card.Partition,
        MvPolynomial.rename Sum.inl
          (MvPolynomial.map (Nat.castRingHom ℂ) (μ.garsiaHaimanKostkaPoly lam)) *
          MvPolynomial.rename Sum.inr (TauCeti.schurPoly (Fin d) ℂ lam) := by
  rw [garsiaHaimanFrobeniusEval_def]
  have hterm : ∀ i j : ℕ,
      MvPolynomial.rename (Sum.inr : Fin d → Fin 2 ⊕ Fin d)
        ((TauCeti.stableSymmetricProj ℂ μ.card d (μ.garsiaHaimanBidegreeFrobenius i j) :
            TauCeti.symmetricHomogeneousSubmodule (Fin d) ℂ μ.card) :
          MvPolynomial (Fin d) ℂ) =
      ∑ lam : μ.card.Partition,
        MvPolynomial.C
          (Module.finrank ℂ
            (Representation.IntertwiningMap (TauCeti.spechtModuleℂ lam).ρ
              (Representation.baseChange ℂ (μ.garsiaHaimanBidegreeRep i j))) : ℂ) *
          MvPolynomial.rename Sum.inr (TauCeti.schurPoly (Fin d) ℂ lam) := fun i j ↦ by
    rw [garsiaHaimanBidegreeFrobenius_eq_sum_stableSchur, map_sum, Submodule.coe_sum, map_sum]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [map_nsmul, Submodule.coe_smul_of_tower, map_nsmul,
      TauCeti.coe_stableSymmetricProj_stableSchur, ← Nat.cast_smul_eq_nsmul ℂ,
      Algebra.smul_def, MvPolynomial.algebraMap_eq]
  simp_rw [hterm, Finset.mul_sum]
  conv_lhs =>
    arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [garsiaHaimanKostkaPoly_def, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_mul, map_pow, MvPolynomial.map_C, Nat.coe_castRingHom, MvPolynomial.map_X,
    MvPolynomial.rename_C, MvPolynomial.rename_X]
  ring

/-- `μ.garsiaHaimanFrobeniusEval d` is symmetric under all permutations `τ : Equiv.Perm (Fin d)`
of the alphabet variables `Z`. -/
theorem rename_sumCongr_garsiaHaimanFrobeniusEval (μ : YoungDiagram) (d : ℕ)
    (τ : Equiv.Perm (Fin d)) :
    MvPolynomial.rename (Equiv.sumCongr (Equiv.refl (Fin 2)) τ)
        (μ.garsiaHaimanFrobeniusEval d) =
      μ.garsiaHaimanFrobeniusEval d := by
  rw [garsiaHaimanFrobeniusEval_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_mul, map_pow, MvPolynomial.rename_X, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.refl_apply, MvPolynomial.rename_rename]
  have hcomp : (Equiv.sumCongr (Equiv.refl (Fin 2)) τ ∘ Sum.inr : Fin d → Fin 2 ⊕ Fin d) =
      Sum.inr ∘ τ := rfl
  have hsymm : MvPolynomial.IsSymmetric
      ((TauCeti.stableSymmetricProj ℂ μ.card d (μ.garsiaHaimanBidegreeFrobenius i j) :
          TauCeti.symmetricHomogeneousSubmodule (Fin d) ℂ μ.card) :
        MvPolynomial (Fin d) ℂ) :=
    (TauCeti.mem_symmetricHomogeneousSubmodule.mp
      (TauCeti.stableSymmetricProj ℂ μ.card d (μ.garsiaHaimanBidegreeFrobenius i j)).property).1
  rw [hcomp, ← MvPolynomial.rename_rename, hsymm τ]

/-- Alphabet-truncation stability for `garsiaHaimanFrobeniusEval`: specializing the last alphabet
variable `X (.inr (Fin.last d))` to `0` recovers `μ.garsiaHaimanFrobeniusEval d`. -/
theorem aeval_snoc_zero_garsiaHaimanFrobeniusEval (μ : YoungDiagram) (d : ℕ) :
    MvPolynomial.aeval
        (Sum.elim (fun k : Fin 2 ↦ (MvPolynomial.X (.inl k) : MvPolynomial (Fin 2 ⊕ Fin d) ℂ))
          (Fin.snoc (fun k : Fin d ↦ MvPolynomial.X (.inr k)) 0))
        (μ.garsiaHaimanFrobeniusEval (d + 1)) =
      μ.garsiaHaimanFrobeniusEval d := by
  let ev : MvPolynomial (Fin 2 ⊕ Fin (d + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin 2 ⊕ Fin d) ℂ :=
    MvPolynomial.aeval
      (Sum.elim (fun k : Fin 2 ↦ (MvPolynomial.X (.inl k) : MvPolynomial (Fin 2 ⊕ Fin d) ℂ))
        (Fin.snoc (fun k : Fin d ↦ MvPolynomial.X (.inr k)) 0))
  change ev (μ.garsiaHaimanFrobeniusEval (d + 1)) = μ.garsiaHaimanFrobeniusEval d
  have hcomm : ∀ p : MvPolynomial (Fin (d + 1)) ℂ,
      ev (MvPolynomial.rename Sum.inr p) =
        MvPolynomial.rename Sum.inr
          (MvPolynomial.aeval
            (Fin.snoc (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℂ) 0) p) := by
    have halg : ev.comp (MvPolynomial.rename (R := ℂ) Sum.inr) =
        (MvPolynomial.rename (R := ℂ) (Sum.inr : Fin d → Fin 2 ⊕ Fin d)).comp
          (MvPolynomial.aeval
            (Fin.snoc (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℂ) 0)) := by
      ext r
      induction r using Fin.lastCases with
      | last => simp [ev]
      | cast k => simp [ev]
    exact fun p ↦ DFunLike.congr_fun halg p
  rw [garsiaHaimanFrobeniusEval_def, garsiaHaimanFrobeniusEval_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ev, map_mul, map_pow, MvPolynomial.aeval_X, Sum.elim_inl]
  congr 1
  rw [hcomm, TauCeti.aeval_snoc_zero_stableSymmetricProj]

/-! ### 2. Haglund's combinatorial transformed Macdonald polynomials -/

/-- Filter-cardinality characterization of `YoungDiagram.armLength`: cells strictly right of `u`
in the same row. -/
theorem armLength_eq_card_filter (μ : YoungDiagram) (u : ℕ × ℕ) :
    μ.armLength u = (μ.cells.filter fun v ↦ v.1 = u.1 ∧ u.2 < v.2).card := by
  rw [← μ.card_arm]
  congr 1
  ext v
  simp [YoungDiagram.mem_arm]

/-- Filter-cardinality characterization of `YoungDiagram.legLength`: cells strictly below `u`
in the same column (larger first coordinate in $0$-indexed English coordinates). -/
theorem legLength_eq_card_filter (μ : YoungDiagram) (u : ℕ × ℕ) :
    μ.legLength u = (μ.cells.filter fun v ↦ v.2 = u.2 ∧ u.1 < v.1).card := by
  rw [← μ.card_leg]
  congr 1
  ext v
  simp [YoungDiagram.mem_leg]

/-- Descent set $\mathrm{Des}(\sigma)$ of a diagram filling `σ : ↥μ.cells → α`: cells
`u = (r, c) ∈ μ` with `1 ≤ r` and `σ(r - 1, c) < σ(r, c)`. -/
def haglundDes (μ : YoungDiagram) {α : Type*} [LinearOrder α]
    (σ : ↥μ.cells → α) : Finset ↥μ.cells :=
  Finset.univ.filter fun u : ↥μ.cells ↦
    1 ≤ (u : ℕ × ℕ).1 ∧
      σ ⟨((u : ℕ × ℕ).1 - 1, (u : ℕ × ℕ).2),
        (mem_cells _).mpr
          (μ.up_left_mem (Nat.sub_le _ _) le_rfl ((mem_cells _).mp u.property))⟩ < σ u

/-- Definitional expansion of `YoungDiagram.haglundDes`. -/
theorem haglundDes_def (μ : YoungDiagram) {α : Type*} [LinearOrder α] (σ : ↥μ.cells → α) :
    μ.haglundDes σ =
      Finset.univ.filter fun u : ↥μ.cells ↦
        1 ≤ (u : ℕ × ℕ).1 ∧
          σ ⟨((u : ℕ × ℕ).1 - 1, (u : ℕ × ℕ).2),
            (mem_cells _).mpr
              (μ.up_left_mem (Nat.sub_le _ _) le_rfl ((mem_cells _).mp u.property))⟩ <
            σ u := by
  rfl

@[simp, grind =] theorem mem_haglundDes_iff {μ : YoungDiagram} {α : Type*} [LinearOrder α]
    {σ : ↥μ.cells → α} {u : ↥μ.cells} :
    u ∈ μ.haglundDes σ ↔
      1 ≤ (u : ℕ × ℕ).1 ∧
        σ ⟨((u : ℕ × ℕ).1 - 1, (u : ℕ × ℕ).2),
          (mem_cells _).mpr
            (μ.up_left_mem (Nat.sub_le _ _) le_rfl ((mem_cells _).mp u.property))⟩ <
          σ u := by
  simp [haglundDes_def]

/-- Haglund major index
$\mathrm{maj}(\sigma) = \sum_{u \in \mathrm{Des}(\sigma)} (\mathrm{leg}_\mu(u) + 1)$ of a filling
`σ : ↥μ.cells → α`. -/
def haglundMaj (μ : YoungDiagram) {α : Type*} [LinearOrder α] (σ : ↥μ.cells → α) : ℕ :=
  ∑ u ∈ μ.haglundDes σ, (μ.legLength (u : ℕ × ℕ) + 1)

/-- Definitional expansion of `YoungDiagram.haglundMaj`. -/
theorem haglundMaj_def (μ : YoungDiagram) {α : Type*} [LinearOrder α] (σ : ↥μ.cells → α) :
    μ.haglundMaj σ = ∑ u ∈ μ.haglundDes σ, (μ.legLength (u : ℕ × ℕ) + 1) := by
  rfl

/-- Set $\mathrm{Inv}(\sigma)$ of attacking inversion pairs `(u, v)` of `σ : ↥μ.cells → α`:
ordered pairs of cells in `μ` either in the same row with `u.2 < v.2` or in consecutive rows
`u.1 = v.1 + 1` with `v.2 < u.2`, satisfying `σ v < σ u`. -/
def haglundAttackInvPairs (μ : YoungDiagram) {α : Type*} [LinearOrder α]
    (σ : ↥μ.cells → α) : Finset (↥μ.cells × ↥μ.cells) :=
  Finset.univ.filter fun p : ↥μ.cells × ↥μ.cells ↦
    (((p.1 : ℕ × ℕ).1 = (p.2 : ℕ × ℕ).1 ∧ (p.1 : ℕ × ℕ).2 < (p.2 : ℕ × ℕ).2) ∨
      ((p.1 : ℕ × ℕ).1 = (p.2 : ℕ × ℕ).1 + 1 ∧ (p.2 : ℕ × ℕ).2 < (p.1 : ℕ × ℕ).2)) ∧
      σ p.2 < σ p.1

/-- Definitional expansion of `YoungDiagram.haglundAttackInvPairs`. -/
theorem haglundAttackInvPairs_def (μ : YoungDiagram) {α : Type*} [LinearOrder α]
    (σ : ↥μ.cells → α) :
    μ.haglundAttackInvPairs σ =
      Finset.univ.filter fun p : ↥μ.cells × ↥μ.cells ↦
        (((p.1 : ℕ × ℕ).1 = (p.2 : ℕ × ℕ).1 ∧ (p.1 : ℕ × ℕ).2 < (p.2 : ℕ × ℕ).2) ∨
          ((p.1 : ℕ × ℕ).1 = (p.2 : ℕ × ℕ).1 + 1 ∧ (p.2 : ℕ × ℕ).2 < (p.1 : ℕ × ℕ).2)) ∧
          σ p.2 < σ p.1 := by
  rfl

@[simp, grind =] theorem mem_haglundAttackInvPairs_iff {μ : YoungDiagram} {α : Type*}
    [LinearOrder α] {σ : ↥μ.cells → α} {p : ↥μ.cells × ↥μ.cells} :
    p ∈ μ.haglundAttackInvPairs σ ↔
      (((p.1 : ℕ × ℕ).1 = (p.2 : ℕ × ℕ).1 ∧ (p.1 : ℕ × ℕ).2 < (p.2 : ℕ × ℕ).2) ∨
        ((p.1 : ℕ × ℕ).1 = (p.2 : ℕ × ℕ).1 + 1 ∧ (p.2 : ℕ × ℕ).2 < (p.1 : ℕ × ℕ).2)) ∧
        σ p.2 < σ p.1 := by
  simp [haglundAttackInvPairs_def]

/-- **Unconditional nonnegativity guard for Haglund's inversion statistic**: for every Young diagram
`μ` and every filling `σ : ↥μ.cells → α`, the total arm length over `μ.haglundDes σ` never exceeds
the number of attacking inversion pairs `(μ.haglundAttackInvPairs σ).card`. -/
theorem sum_armLength_le_card_haglundAttackInvPairs (μ : YoungDiagram)
    {α : Type*} [LinearOrder α] (σ : ↥μ.cells → α) :
    (∑ u ∈ μ.haglundDes σ, μ.armLength (u : ℕ × ℕ)) ≤
      (μ.haglundAttackInvPairs σ).card := by
  let armSub (u : ↥μ.cells) : Finset ↥μ.cells :=
    Finset.univ.filter fun y : ↥μ.cells ↦
      (y : ℕ × ℕ).1 = (u : ℕ × ℕ).1 ∧ (u : ℕ × ℕ).2 < (y : ℕ × ℕ).2
  have hcard_armSub : ∀ u : ↥μ.cells, (armSub u).card = μ.armLength (u : ℕ × ℕ) := fun u ↦ by
    rw [armLength_eq_card_filter, ← Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext v
    by_cases hv : v ∈ μ
    · simp [armSub, hv]
    · simp [hv]
  let S : Finset (Σ _ : ↥μ.cells, ↥μ.cells) := (μ.haglundDes σ).sigma armSub
  have hcard_S : S.card = ∑ u ∈ μ.haglundDes σ, μ.armLength (u : ℕ × ℕ) := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun u _ ↦ hcard_armSub u
  let above (u : ↥μ.cells) : ↥μ.cells :=
    ⟨((u : ℕ × ℕ).1 - 1, (u : ℕ × ℕ).2),
      (mem_cells _).mpr (μ.up_left_mem (Nat.sub_le _ _) le_rfl ((mem_cells _).mp u.property))⟩
  let ψ (q : Σ _ : ↥μ.cells, ↥μ.cells) : ↥μ.cells × ↥μ.cells :=
    if σ q.2 < σ q.1 then (q.1, q.2) else (q.2, above q.1)
  rw [← hcard_S]
  refine Finset.card_le_card_of_injOn ψ (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_)
  · rcases q with ⟨u, y⟩
    obtain ⟨hu, hy⟩ := Finset.mem_sigma.mp hq
    dsimp only at hu hy
    obtain ⟨hr1, hdes⟩ := mem_haglundDes_iff.mp hu
    obtain ⟨hy_row, hy_col⟩ :
        (y : ℕ × ℕ).1 = (u : ℕ × ℕ).1 ∧ (u : ℕ × ℕ).2 < (y : ℕ × ℕ).2 := by
      simpa [armSub] using hy
    dsimp only [ψ]
    split_ifs with hlt
    · exact mem_haglundAttackInvPairs_iff.mpr ⟨Or.inl ⟨hy_row.symm, hy_col⟩, hlt⟩
    · have hrow_succ : (y : ℕ × ℕ).1 = (above u : ℕ × ℕ).1 + 1 := by
        change (y : ℕ × ℕ).1 = ((u : ℕ × ℕ).1 - 1) + 1
        omega
      exact mem_haglundAttackInvPairs_iff.mpr
        ⟨Or.inr ⟨hrow_succ, hy_col⟩, lt_of_lt_of_le hdes (not_lt.mp hlt)⟩
  · rcases q₁ with ⟨u₁, y₁⟩
    rcases q₂ with ⟨u₂, y₂⟩
    obtain ⟨hu₁, hy₁⟩ := Finset.mem_sigma.mp hq₁
    obtain ⟨hu₂, hy₂⟩ := Finset.mem_sigma.mp hq₂
    have hr₁ : 1 ≤ (u₁ : ℕ × ℕ).1 := (mem_haglundDes_iff.mp hu₁).1
    have hr₂ : 1 ≤ (u₂ : ℕ × ℕ).1 := (mem_haglundDes_iff.mp hu₂).1
    have hy₁_row : (y₁ : ℕ × ℕ).1 = (u₁ : ℕ × ℕ).1 := (Finset.mem_filter.mp hy₁).2.1
    have hy₂_row : (y₂ : ℕ × ℕ).1 = (u₂ : ℕ × ℕ).1 := (Finset.mem_filter.mp hy₂).2.1
    dsimp only [ψ] at heq
    split_ifs at heq with h₁ h₂
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rfl
    · obtain ⟨heq1, heq2⟩ := Prod.mk.inj heq
      have hf1 : (u₁ : ℕ × ℕ).1 = (y₂ : ℕ × ℕ).1 :=
        congrArg (fun z : ↥μ.cells ↦ (z : ℕ × ℕ).1) heq1
      have hf2 : (y₁ : ℕ × ℕ).1 = (u₂ : ℕ × ℕ).1 - 1 :=
        congrArg (fun z : ↥μ.cells ↦ (z : ℕ × ℕ).1) heq2
      omega
    · obtain ⟨heq1, heq2⟩ := Prod.mk.inj heq
      have hf1 : (y₁ : ℕ × ℕ).1 = (u₂ : ℕ × ℕ).1 :=
        congrArg (fun z : ↥μ.cells ↦ (z : ℕ × ℕ).1) heq1
      have hf2 : (u₁ : ℕ × ℕ).1 - 1 = (y₂ : ℕ × ℕ).1 :=
        congrArg (fun z : ↥μ.cells ↦ (z : ℕ × ℕ).1) heq2
      omega
    · obtain ⟨rfl, habove⟩ := Prod.mk.inj heq
      have hcol : (u₁ : ℕ × ℕ).2 = (u₂ : ℕ × ℕ).2 := by
        simpa [above] using congrArg (fun z : ↥μ.cells ↦ (z : ℕ × ℕ).2) habove
      have hu_eq : u₁ = u₂ := Subtype.ext (Prod.ext (hy₁_row.symm.trans hy₂_row) hcol)
      subst hu_eq
      rfl

/-- Haglund's reduced inversion statistic
$\mathrm{inv}(\sigma) = |\mathrm{Inv}(\sigma)| - \sum_{u \in \mathrm{Des}(\sigma)}
\mathrm{arm}_\mu(u)$ of a filling `σ : ↥μ.cells → α`. -/
def haglundInv (μ : YoungDiagram) {α : Type*} [LinearOrder α] (σ : ↥μ.cells → α) : ℕ :=
  (μ.haglundAttackInvPairs σ).card - ∑ u ∈ μ.haglundDes σ, μ.armLength (u : ℕ × ℕ)

/-- Definitional expansion of `YoungDiagram.haglundInv`. -/
theorem haglundInv_def (μ : YoungDiagram) {α : Type*} [LinearOrder α] (σ : ↥μ.cells → α) :
    μ.haglundInv σ =
      (μ.haglundAttackInvPairs σ).card - ∑ u ∈ μ.haglundDes σ, μ.armLength (u : ℕ × ℕ) := by
  rfl

/-- Exact additive identity `inv(σ) + ∑_{u ∈ Des(σ)} arm_μ(u) = |Inv(σ)|`, witnessing that no
underflow occurs in the truncated subtraction defining `YoungDiagram.haglundInv`. -/
theorem haglundInv_add_sum_armLength (μ : YoungDiagram) {α : Type*} [LinearOrder α]
    (σ : ↥μ.cells → α) :
    μ.haglundInv σ + ∑ u ∈ μ.haglundDes σ, μ.armLength (u : ℕ × ℕ) =
      (μ.haglundAttackInvPairs σ).card :=
  Nat.sub_add_cancel (μ.sum_armLength_le_card_haglundAttackInvPairs σ)

/-- Post-composing a filling with any strictly monotone map leaves `haglundDes` unchanged. -/
theorem haglundDes_comp_strictMono (μ : YoungDiagram) {α β : Type*}
    [LinearOrder α] [LinearOrder β] {f : α → β} (hf : StrictMono f) (σ : ↥μ.cells → α) :
    μ.haglundDes (f ∘ σ) = μ.haglundDes σ := by
  ext u
  simp [hf.lt_iff_lt]

/-- Post-composing a filling with any strictly monotone map leaves `haglundMaj` unchanged. -/
theorem haglundMaj_comp_strictMono (μ : YoungDiagram) {α β : Type*}
    [LinearOrder α] [LinearOrder β] {f : α → β} (hf : StrictMono f) (σ : ↥μ.cells → α) :
    μ.haglundMaj (f ∘ σ) = μ.haglundMaj σ := by
  rw [haglundMaj_def, haglundMaj_def, μ.haglundDes_comp_strictMono hf]

/-- Post-composing a filling with any strictly monotone map leaves `haglundAttackInvPairs`
unchanged. -/
theorem haglundAttackInvPairs_comp_strictMono (μ : YoungDiagram) {α β : Type*}
    [LinearOrder α] [LinearOrder β] {f : α → β} (hf : StrictMono f) (σ : ↥μ.cells → α) :
    μ.haglundAttackInvPairs (f ∘ σ) = μ.haglundAttackInvPairs σ := by
  ext p
  simp [hf.lt_iff_lt]

/-- Post-composing a filling with any strictly monotone map leaves `haglundInv` unchanged. -/
theorem haglundInv_comp_strictMono (μ : YoungDiagram) {α β : Type*}
    [LinearOrder α] [LinearOrder β] {f : α → β} (hf : StrictMono f) (σ : ↥μ.cells → α) :
    μ.haglundInv (f ∘ σ) = μ.haglundInv σ := by
  rw [haglundInv_def, haglundInv_def, μ.haglundAttackInvPairs_comp_strictMono hf,
    μ.haglundDes_comp_strictMono hf]

/-- Haglund's combinatorial transformed Macdonald polynomial
$\widetilde{H}_\mu(z_0, \dots, z_{d-1}; t, q)$ evaluated in `d` variables, where `X (.inl 0) = t`
weights `haglundMaj`, `X (.inl 1) = q` weights `haglundInv`, and `X (.inr k) = z_k`. -/
noncomputable def transformedMacdonaldEval (μ : YoungDiagram) (d : ℕ) :
    MvPolynomial (Fin 2 ⊕ Fin d) ℂ :=
  ∑ σ : ↥μ.cells → Fin d,
    MvPolynomial.X (.inl 0) ^ μ.haglundMaj σ *
      MvPolynomial.X (.inl 1) ^ μ.haglundInv σ *
      ∏ u : ↥μ.cells, MvPolynomial.X (.inr (σ u))

/-- Definitional expansion of `YoungDiagram.transformedMacdonaldEval`. -/
theorem transformedMacdonaldEval_def (μ : YoungDiagram) (d : ℕ) :
    μ.transformedMacdonaldEval d =
      ∑ σ : ↥μ.cells → Fin d,
        MvPolynomial.X (.inl 0) ^ μ.haglundMaj σ *
          MvPolynomial.X (.inl 1) ^ μ.haglundInv σ *
          ∏ u : ↥μ.cells, MvPolynomial.X (.inr (σ u)) := by
  rfl

/-- Haglund's combinatorial transformed Macdonald series $\widetilde{H}_\mu(Z; t, q)$ as the
compatible family of finite-alphabet polynomials `μ.transformedMacdonaldEval d` over all `d : ℕ`. -/
noncomputable def transformedMacdonaldH (μ : YoungDiagram) :
    ∀ d : ℕ, MvPolynomial (Fin 2 ⊕ Fin d) ℂ :=
  fun d ↦ μ.transformedMacdonaldEval d

/-- Definitional expansion of `YoungDiagram.transformedMacdonaldH`. -/
theorem transformedMacdonaldH_def (μ : YoungDiagram) :
    μ.transformedMacdonaldH = fun d ↦ μ.transformedMacdonaldEval d := by
  rfl

@[simp, grind =] theorem transformedMacdonaldH_apply (μ : YoungDiagram) (d : ℕ) :
    μ.transformedMacdonaldH d = μ.transformedMacdonaldEval d := by
  rfl

/-- Alphabet-truncation stability for `transformedMacdonaldEval`: setting the last alphabet
variable `X (.inr (Fin.last d))` to `0` in `μ.transformedMacdonaldEval (d + 1)` recovers
`μ.transformedMacdonaldEval d`. -/
theorem aeval_snoc_zero_transformedMacdonaldEval (μ : YoungDiagram) (d : ℕ) :
    MvPolynomial.aeval
        (Sum.elim (fun k : Fin 2 ↦ (MvPolynomial.X (.inl k) : MvPolynomial (Fin 2 ⊕ Fin d) ℂ))
          (Fin.snoc (fun k : Fin d ↦ MvPolynomial.X (.inr k)) 0))
        (μ.transformedMacdonaldEval (d + 1)) =
      μ.transformedMacdonaldEval d := by
  classical
  rw [transformedMacdonaldEval_def, transformedMacdonaldEval_def, map_sum]
  let emb : (↥μ.cells → Fin d) → (↥μ.cells → Fin (d + 1)) := fun τ ↦ Fin.castSucc ∘ τ
  have hemb_inj : Function.Injective emb := fun τ₁ τ₂ h ↦
    funext fun u ↦ (Fin.castSucc_injective d) (congrFun h u)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [μ.haglundMaj_comp_strictMono Fin.strictMono_castSucc,
      μ.haglundInv_comp_strictMono Fin.strictMono_castSucc]
    simp only [emb, map_mul, map_pow, map_prod, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr,
      Function.comp_apply, Fin.snoc_castSucc]
  · intro σ _ hnot
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hnot
    push Not at hnot
    have hex : ∃ u : ↥μ.cells, σ u = Fin.last d := by
      by_contra hall
      push Not at hall
      let τ : ↥μ.cells → Fin d := fun u ↦
        ⟨(σ u).val, Nat.lt_of_le_of_ne (Fin.is_le (σ u))
          (fun hval ↦ hall u (Fin.ext hval))⟩
      exact hnot τ (funext fun u ↦ Fin.ext rfl)
    obtain ⟨u₀, hu₀⟩ := hex
    simp only [map_mul, map_pow, map_prod, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.prod_eq_zero (Finset.mem_univ u₀) (by rw [hu₀, Fin.snoc_last]), mul_zero]

private lemma garsiaHaimanFrobeniusEval_eq_transformedMacdonaldEval_of_all_zero_zero
    {μ : YoungDiagram} (hcard : μ.card ≤ 1)
    (hfin : Module.finrank ℚ μ.GarsiaHaimanModule = 1)
    (hcells : ∀ u : ↥μ.cells, (u : ℕ × ℕ) = (0, 0)) (d : ℕ) :
    μ.garsiaHaimanFrobeniusEval d = μ.transformedMacdonaldEval d := by
  classical
  have hbx : μ.garsiaHaimanBidegX = 0 := by
    rw [garsiaHaimanBidegX_def]
    exact Finset.sum_eq_zero fun c hc ↦ congrArg Prod.fst (hcells ⟨c, hc⟩)
  have hby : μ.garsiaHaimanBidegY = 0 := by
    rw [garsiaHaimanBidegY_def]
    exact Finset.sum_eq_zero fun c hc ↦ congrArg Prod.snd (hcells ⟨c, hc⟩)
  have hfin00 : Module.finrank ℚ (μ.garsiaHaimanBidegree 0 0) = 1 := by
    have hsum := μ.finrank_garsiaHaimanModule_eq_sum_bidegree
    rw [hbx, hby, Finset.sum_range_one, Finset.sum_range_one, hfin] at hsum
    exact hsum.symm
  have hfac : μ.card.factorial = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · simp [h0]
    · simp [h1]
  have hsub_fin : Subsingleton (Fin μ.card) :=
    ⟨fun i j ↦ Fin.ext (by have := i.isLt; have := j.isLt; omega)⟩
  have huniv_perm : (Finset.univ : Finset (Equiv.Perm (Fin μ.card))) = {1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Equiv.ext fun i ↦ hsub_fin.elim _ _
  have hlhs : μ.garsiaHaimanFrobeniusEval d =
      ∑ σ : ↥μ.cells → Fin d, ∏ u : ↥μ.cells, MvPolynomial.X (.inr (σ u)) := by
    rw [garsiaHaimanFrobeniusEval_eq_sum_psumPart, hbx, hby, Finset.sum_range_one,
      Finset.sum_range_one, huniv_perm, Finset.sum_singleton, Representation.char_one,
      hfin00, hfac]
    simp only [pow_zero, one_mul, Nat.cast_one, Rat.cast_one, inv_one, one_smul]
    rw [TauCeti.psumPart_partition_eq_sum_prod_X, Finset.sum_filter, map_sum]
    let e : (Fin μ.card → Fin d) ≃ (↥μ.cells → Fin d) :=
      Equiv.arrowCongr μ.garsiaHaimanCellEquiv (Equiv.refl (Fin d))
    refine Fintype.sum_equiv e _ _ fun f ↦ ?_
    rw [ite_eq_left (by ext i; rfl), map_prod]
    refine Fintype.prod_equiv μ.garsiaHaimanCellEquiv _ _ fun i ↦ ?_
    simp [e]
  have hrhs : μ.transformedMacdonaldEval d =
      ∑ σ : ↥μ.cells → Fin d, ∏ u : ↥μ.cells, MvPolynomial.X (.inr (σ u)) := by
    rw [transformedMacdonaldEval_def]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hdes : μ.haglundDes σ = ∅ := by
      ext u
      simp only [mem_haglundDes_iff, hcells u, Finset.notMem_empty, iff_false]
      omega
    have hinv : μ.haglundAttackInvPairs σ = ∅ := by
      ext ⟨u, v⟩
      simp only [mem_haglundAttackInvPairs_iff, hcells u, hcells v, Finset.notMem_empty,
        iff_false]
      omega
    simp [haglundMaj_def, haglundInv_def, hdes, hinv]
  rw [hlhs, hrhs]

@[simp, grind =] theorem transformedMacdonaldEval_bot (d : ℕ) :
    (⊥ : YoungDiagram).transformedMacdonaldEval d = 1 := by
  have hempty : IsEmpty ↥(⊥ : YoungDiagram).cells := by
    change IsEmpty ↥(∅ : Finset (ℕ × ℕ))
    infer_instance
  rw [transformedMacdonaldEval_def]
  let σ₀ : ↥(⊥ : YoungDiagram).cells → Fin d := isEmptyElim
  have huniv : (Finset.univ : Finset (↥(⊥ : YoungDiagram).cells → Fin d)) = {σ₀} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext u
    exact isEmptyElim u
  rw [huniv, Finset.sum_singleton]
  have hdes : (⊥ : YoungDiagram).haglundDes σ₀ = ∅ := Finset.eq_empty_of_isEmpty _
  have hinv : (⊥ : YoungDiagram).haglundAttackInvPairs σ₀ = ∅ := Finset.eq_empty_of_isEmpty _
  simp [haglundMaj_def, haglundInv_def, hdes, hinv]

@[simp, grind =] theorem garsiaHaimanFrobeniusEval_bot (d : ℕ) :
    (⊥ : YoungDiagram).garsiaHaimanFrobeniusEval d = 1 := by
  rw [garsiaHaimanFrobeniusEval_eq_transformedMacdonaldEval_of_all_zero_zero
    (Nat.zero_le _) finrank_garsiaHaimanModule_bot
    (fun u ↦ False.elim (Finset.notMem_empty _ u.property)),
    transformedMacdonaldEval_bot]

/-- **Base case $n = 0$ under standard Lean axioms**: for the empty Young diagram `⊥`, the bigraded
Frobenius series equals Haglund's transformed Macdonald series. -/
theorem garsiaHaimanFrobeniusSeries_bot :
    (⊥ : YoungDiagram).garsiaHaimanFrobeniusSeries =
      (⊥ : YoungDiagram).transformedMacdonaldH := by
  funext d
  simp

/-- **Base case $n = 1$ under standard Lean axioms**: for every single-cell Young diagram `μ`
(`μ.card = 1`), the bigraded Frobenius series equals Haglund's transformed Macdonald series. -/
theorem garsiaHaimanFrobeniusSeries_of_card_eq_one {μ : YoungDiagram} (h : μ.card = 1) :
    μ.garsiaHaimanFrobeniusSeries = μ.transformedMacdonaldH := by
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h
  have hu_mem : u ∈ μ := (mem_cells u).mp (hu ▸ Finset.mem_singleton_self u)
  have h00_mem : (0, 0) ∈ μ.cells :=
    (mem_cells (0, 0)).mpr (μ.up_left_mem (Nat.zero_le u.1) (Nat.zero_le u.2) hu_mem)
  have hcells : μ.cells = {(0, 0)} := hu.trans ((Finset.mem_singleton.mp (hu ▸ h00_mem)) ▸ rfl)
  funext d
  exact garsiaHaimanFrobeniusEval_eq_transformedMacdonaldEval_of_all_zero_zero h.le
    (finrank_garsiaHaimanModule_of_card_eq_one h)
    (fun v ↦ Finset.mem_singleton.mp (hcells ▸ v.property)) d

/-! ### 3. The open Bergeron–Garsia $\frac{n!}{k}$ harmonic intersection conjecture -/

/-- Harmonic derivative space $D_\mu$ transported into `MvPolynomial (Fin n ⊕ Fin n) ℚ` along an
equality `h : μ.card = n` via `MvPolynomial.bivarCastEquiv h`. -/
noncomputable def garsiaHaimanHarmonicOfCard (μ : YoungDiagram) {n : ℕ} (h : μ.card = n) :
    Submodule ℚ (MvPolynomial (Fin n ⊕ Fin n) ℚ) :=
  μ.garsiaHaimanHarmonic.map (MvPolynomial.bivarCastEquiv h).toLinearMap

/-- Definitional expansion of `YoungDiagram.garsiaHaimanHarmonicOfCard`. -/
theorem garsiaHaimanHarmonicOfCard_def (μ : YoungDiagram) {n : ℕ} (h : μ.card = n) :
    μ.garsiaHaimanHarmonicOfCard h =
      μ.garsiaHaimanHarmonic.map (MvPolynomial.bivarCastEquiv h).toLinearMap := by
  rfl

@[simp, grind =] theorem garsiaHaimanHarmonicOfCard_rfl (μ : YoungDiagram) :
    μ.garsiaHaimanHarmonicOfCard rfl = μ.garsiaHaimanHarmonic := by
  ext p
  simp [garsiaHaimanHarmonicOfCard_def]

/-- `garsiaHaimanHarmonicOfCard` realizes `MvPolynomial.biexponentHarmonic` directly in the shared
polynomial ring `MvPolynomial (Fin n ⊕ Fin n) ℚ`. -/
theorem garsiaHaimanHarmonicOfCard_eq_biexponentHarmonic (μ : YoungDiagram) {n : ℕ}
    (h : μ.card = n) :
    μ.garsiaHaimanHarmonicOfCard h =
      MvPolynomial.biexponentHarmonic
        (fun j : Fin n ↦ (μ.garsiaHaimanCellEquiv ((finCongr h).symm j) : ℕ × ℕ)) := by
  subst h
  simpa using (μ.biexponentHarmonic_equiv_cells μ.garsiaHaimanCellEquiv).symm

/-- Transporting `μ.garsiaHaimanHarmonic` along `h : μ.card = n` preserves its `ℚ`-dimension. -/
theorem finrank_garsiaHaimanHarmonicOfCard (μ : YoungDiagram) {n : ℕ} (h : μ.card = n) :
    Module.finrank ℚ (μ.garsiaHaimanHarmonicOfCard h) =
      Module.finrank ℚ μ.garsiaHaimanHarmonic :=
  (MvPolynomial.bivarCastEquiv h).toLinearEquiv.finrank_map_eq μ.garsiaHaimanHarmonic

/-- Deleting any removable corner `c : ↥lam.corners` from a Young diagram `lam` of cardinality
`n + 1` produces a Young diagram of cardinality `n`. -/
theorem card_erase_of_mem_corners {lam : YoungDiagram} {n : ℕ} (hlam : lam.card = n + 1)
    (c : ↥lam.corners) : (lam.erase (c : ℕ × ℕ)).card = n := by
  have hc : lam.IsCorner (c : ℕ × ℕ) := mem_corners.mp c.property
  have hcard := hc.card_erase
  omega

/-- Whenever a Young diagram `lam` of cardinality `n + 1` has at least `k ≥ 1` distinct removable
corners `c : Fin k ↪ ↥lam.corners`, `k` divides `n.factorial`. -/
theorem dvd_factorial_of_embedding_corners {n k : ℕ} (hk : 1 ≤ k) {lam : YoungDiagram}
    (hlam : lam.card = n + 1) (c : Fin k ↪ ↥lam.corners) : k ∣ n.factorial := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact one_dvd _
  · suffices hkn : k ≤ n from Nat.dvd_factorial (by omega) hkn
    have hc0_mem : (c ⟨0, by omega⟩ : ℕ × ℕ) ∈ lam :=
      (mem_corners.mp (c ⟨0, by omega⟩).property).mem
    have h00_mem : (0, 0) ∈ lam.cells :=
      (mem_cells (0, 0)).mpr (lam.up_left_mem (Nat.zero_le _) (Nat.zero_le _) hc0_mem)
    have h00_not_corner : ¬ lam.IsCorner (0, 0) := fun h00 ↦ by
      have eq0 : (c ⟨0, by omega⟩ : ℕ × ℕ) = (0, 0) :=
        h00.eq_of_le (mem_corners.mp (c ⟨0, by omega⟩).property).mem ⟨Nat.zero_le _, Nat.zero_le _⟩
      have eq1 : (c ⟨1, by omega⟩ : ℕ × ℕ) = (0, 0) :=
        h00.eq_of_le (mem_corners.mp (c ⟨1, by omega⟩).property).mem ⟨Nat.zero_le _, Nat.zero_le _⟩
      have hinj : (⟨0, by omega⟩ : Fin k) = ⟨1, by omega⟩ :=
        c.injective (Subtype.ext (eq0.trans eq1.symm))
      have h01 : (0 : ℕ) = 1 := congrArg Fin.val hinj
      omega
    let S : Finset (ℕ × ℕ) :=
      Finset.univ.map ⟨fun i : Fin k ↦ (c i : ℕ × ℕ),
        fun i j h ↦ c.injective (Subtype.ext h)⟩
    have h00_notMem : (0, 0) ∉ S := by
      simp only [S, Finset.mem_map, Finset.mem_univ, true_and]
      rintro ⟨i, hi⟩
      exact h00_not_corner (hi ▸ mem_corners.mp (c i).property)
    have hsub : insert (0, 0) S ⊆ lam.cells := by
      rw [Finset.insert_subset_iff]
      refine ⟨h00_mem, fun x hx ↦ ?_⟩
      simp only [S, Finset.mem_map, Finset.mem_univ, true_and] at hx
      obtain ⟨i, rfl⟩ := hx
      exact lam.corners_subset_cells (c i).property
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem h00_notMem, Finset.card_map, Finset.card_univ,
      Fintype.card_fin] at hcard_le
    change k + 1 ≤ lam.card at hcard_le
    omega

/-- **The Bergeron–Garsia $\frac{n!}{k}$ harmonic intersection conjecture** (François Bergeron and
Adriano M. Garsia, *Science fiction and Macdonald's polynomials*, Algebraic methods and $q$-special
functions, CRM Proc. Lecture Notes **22**, Amer. Math. Soc., 1999, 1–52):
for every $n \ge 0$, every $k \ge 1$, every Young diagram `lam` of cardinality `n + 1`, and every
$k$-tuple of pairwise distinct removable corners `c : Fin k ↪ ↥lam.corners`, the intersection in
`MvPolynomial (Fin n ⊕ Fin n) ℚ` of the harmonic derivative spaces of the corner-deleted Young
diagrams `lam.erase (c i)` has dimension $\frac{n!}{k}$, i.e.,
`k * Module.finrank ℚ ↥(⨅ i, (lam.erase (c i)).garsiaHaimanHarmonicOfCard _) = n.factorial`. -/
def BergeronGarsiaConjecture : Prop :=
  ∀ (n k : ℕ), 1 ≤ k → ∀ (lam : YoungDiagram) (hlam : lam.card = n + 1)
    (c : Fin k ↪ ↥lam.corners),
    k * Module.finrank ℚ
      ↥(⨅ i : Fin k,
        (lam.erase (c i : ℕ × ℕ)).garsiaHaimanHarmonicOfCard
          (card_erase_of_mem_corners hlam (c i))) =
      n.factorial

/-- Definitional expansion of `YoungDiagram.BergeronGarsiaConjecture`. -/
theorem bergeronGarsiaConjecture_def :
    BergeronGarsiaConjecture =
      ∀ (n k : ℕ), 1 ≤ k → ∀ (lam : YoungDiagram) (hlam : lam.card = n + 1)
        (c : Fin k ↪ ↥lam.corners),
        k * Module.finrank ℚ
          ↥(⨅ i : Fin k,
            (lam.erase (c i : ℕ × ℕ)).garsiaHaimanHarmonicOfCard
              (card_erase_of_mem_corners hlam (c i))) =
          n.factorial := by
  rfl

/-- Equivalence characterization of `YoungDiagram.BergeronGarsiaConjecture`. -/
theorem bergeronGarsiaConjecture_iff :
    BergeronGarsiaConjecture ↔
      ∀ (n k : ℕ), 1 ≤ k → ∀ (lam : YoungDiagram) (hlam : lam.card = n + 1)
        (c : Fin k ↪ ↥lam.corners),
        k * Module.finrank ℚ
          ↥(⨅ i : Fin k,
            (lam.erase (c i : ℕ × ℕ)).garsiaHaimanHarmonicOfCard
              (card_erase_of_mem_corners hlam (c i))) =
          n.factorial :=
  Iff.rfl

/-- Exact-division reformulation of `YoungDiagram.BergeronGarsiaConjecture`, valid without
remainder loss because `k ∣ n.factorial` holds unconditionally whenever `c : Fin k ↪ ↥lam.corners`
exists (`dvd_factorial_of_embedding_corners`). -/
theorem bergeronGarsiaConjecture_iff_div :
    BergeronGarsiaConjecture ↔
      ∀ (n k : ℕ), 1 ≤ k → ∀ (lam : YoungDiagram) (hlam : lam.card = n + 1)
        (c : Fin k ↪ ↥lam.corners),
        Module.finrank ℚ
          ↥(⨅ i : Fin k,
            (lam.erase (c i : ℕ × ℕ)).garsiaHaimanHarmonicOfCard
              (card_erase_of_mem_corners hlam (c i))) =
          n.factorial / k := by
  refine ⟨fun h n k hk lam hlam c ↦ ?_, fun h n k hk lam hlam c ↦ ?_⟩
  · rw [← h n k hk lam hlam c, Nat.mul_div_right _ (by omega)]
  · rw [h n k hk lam hlam c]
    exact Nat.mul_div_cancel' (dvd_factorial_of_embedding_corners hk hlam c)

end YoungDiagram
