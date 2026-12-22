module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

/-!
# Iterated Cyclic Wreath Products, Sylow Subgroups of Symmetric Groups, and Sylow Index Coprimality

This module constructs the iterated cyclic permutation wreath products $W_{p, r}$ on top of
`TauCeti.PermutationWreathProduct`, proves their geometric-series cardinality formulas and faithful
imprimitive permutation embeddings into $\mathrm{Perm}(\mathrm{Fin}(p^r))$, constructs the explicit
block-product Sylow $\ell$-subgroups $\prod_{r \ge 0} W_{\ell, r}^{a_r} \le \mathfrak{S}_d$ along
the base-$\ell$ digit expansion $d = \sum_{r \ge 0} a_r \ell^r$, and establishes coprimality and
integral Bézout combinations for the indices $[G : P_\ell]$ of Sylow $\ell$-subgroups of any
nontrivial finite group $G$. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.PermutationWreathProduct.iteratedCyclicWreath`,
  `PaperLib.PermutationWreathProduct.instGroupIteratedCyclicWreath`,
  `PaperLib.PermutationWreathProduct.instDecidableEqIteratedCyclicWreath`,
  `PaperLib.PermutationWreathProduct.instFintypeIteratedCyclicWreath`: the iterated cyclic
  permutation wreath product $W_{p, r}$ with $W_{p, 0} = \mathrm{PUnit}$ and
  $W_{p, r + 1} = W_{p, r} \wr_{\mathbb{Z}/p\mathbb{Z}}
  \mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$.
- `PaperLib.PermutationWreathProduct.imprimitivePermHom`,
  `PaperLib.PermutationWreathProduct.zmodProdFinPowEquiv`,
  `PaperLib.PermutationWreathProduct.iteratedCyclicWreathToPerm`: single-step and iterated
  imprimitive permutation representations into $\mathrm{Perm}(\mathrm{Fin}(p^r))$.
- `PaperLib.PermutationWreathProduct.SylowWreathCarrier`,
  `PaperLib.PermutationWreathProduct.digitsBlockEquiv`,
  `PaperLib.PermutationWreathProduct.sylowWreathSigmaHom`,
  `PaperLib.PermutationWreathProduct.sylowWreathToPerm`,
  `PaperLib.PermutationWreathProduct.sylowWreathSubgroup`,
  `PaperLib.PermutationWreathProduct.sylowWreathMulEquiv`,
  `PaperLib.PermutationWreathProduct.sylowWreath`: explicit block-product Sylow $\ell$-subgroups
  of $\mathrm{Perm}(\mathrm{Fin}\,d)$ and their isomorphism to $\prod_r W_{\ell, r}^{a_r}$.

## Main results

- `PaperLib.PermutationWreathProduct.card_iteratedCyclicWreath_geom_sum`,
  `PaperLib.PermutationWreathProduct.card_iteratedCyclicWreath`: geometric-series cardinality
  formula $|W_{p, r}| = p^{\sum_{k < r} p^k} = p^{(p^r - 1)/(p - 1)}$.
- `PaperLib.PermutationWreathProduct.imprimitivePermHom_injective`,
  `PaperLib.PermutationWreathProduct.iteratedCyclicWreathToPerm_injective`: faithfulness of the
  imprimitive permutation embeddings.
- `PaperLib.PermutationWreathProduct.sub_one_mul_padicValNat_factorial_eq`,
  `PaperLib.PermutationWreathProduct.sum_digits_mul_geom_eq_padicValNat_factorial`: Legendre's
  base-$\ell$ digit-sum and geometric-series formulas for $v_\ell(d!)$.
- `PaperLib.PermutationWreathProduct.sylowWreathToPerm_injective`,
  `PaperLib.PermutationWreathProduct.card_sylowWreathSubgroup`,
  `PaperLib.PermutationWreathProduct.isSylow_sylowWreathSubgroup`: faithfulness, cardinality, and
  Sylow property of `PaperLib.PermutationWreathProduct.sylowWreathSubgroup`.
- `PaperLib.Finset.exists_int_linear_comb_gcd`,
  `PaperLib.PermutationWreathProduct.sylow_index_eq_card_div_pow_factorization`,
  `PaperLib.PermutationWreathProduct.gcd_sylow_index_eq_one`,
  `PaperLib.PermutationWreathProduct.exists_int_linear_comb_sylow_index`: coprimality
  $\gcd_{\ell \mid |G|} [G : P_\ell] = 1$ and integral Bézout combinations
  $\sum_{\ell \mid |G|} b_\ell [G : P_\ell] = 1$ for any nontrivial finite group $G$.

## References

- L. Kaloujnine, *La structure des $p$-groupes de Sylow des groupes symétriques finis*,
  Ann. Sci. ÉNS **65** (1948), 239–276, DOI: 10.24033/asens.961.
- J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics, Springer, 1996,
  DOI: 10.1007/978-1-4612-0731-3.
- D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in Mathematics,
  Springer, 1996, DOI: 10.1007/978-1-4419-8594-1.
- J. D. P. Meldrum, *Wreath Products of Groups and Semigroups*, Longman, 1995.
- D. Gorenstein, *Finite Groups*, AMS Chelsea Publishing, 2007, ISBN: 978-0-8218-4342-0.
-/

public section

namespace PaperLib

namespace PermutationWreathProduct

open _root_.TauCeti (PermutationWreathProduct)

/-! ### 1. Iterated cyclic wreath products and geometric-sum cardinality -/

/-- Bundled carrier and group structure for the iterated cyclic permutation wreath product of
depth `r`. -/
@[expose] def iteratedCyclicWreathGroupAux (p : ℕ) [NeZero p] : ℕ → Σ G : Type, Group G
  | 0 => ⟨PUnit.{1}, inferInstance⟩
  | r + 1 =>
    let IH := iteratedCyclicWreathGroupAux p r
    let _ : Group IH.1 := IH.2
    ⟨PermutationWreathProduct IH.1 (Multiplicative (ZMod p)) (ZMod p), inferInstance⟩

/-- The iterated cyclic permutation wreath product $W_{p, r}$ of depth $r$ for $p \ge 1$, with
$W_{p, 0} = \mathrm{PUnit}$ and $W_{p, r + 1} = W_{p, r} \wr_{\mathbb{Z}/p\mathbb{Z}}
\mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$. -/
@[expose] def iteratedCyclicWreath (p : ℕ) [NeZero p] (r : ℕ) : Type :=
  (iteratedCyclicWreathGroupAux p r).1

/-- Group structure on `iteratedCyclicWreath p r`. -/
instance instGroupIteratedCyclicWreath (p : ℕ) [NeZero p] (r : ℕ) :
    Group (iteratedCyclicWreath p r) :=
  (iteratedCyclicWreathGroupAux p r).2

/-- At depth `0`, `iteratedCyclicWreath p 0` is definitionally `PUnit`. -/
theorem iteratedCyclicWreath_zero (p : ℕ) [NeZero p] :
    iteratedCyclicWreath p 0 = PUnit.{1} := rfl

/-- At depth `r + 1`, `iteratedCyclicWreath p (r + 1)` is definitionally the permutation wreath
product of `iteratedCyclicWreath p r` by `Multiplicative (ZMod p)` acting on `ZMod p`. -/
theorem iteratedCyclicWreath_succ (p : ℕ) [NeZero p] (r : ℕ) :
    iteratedCyclicWreath p (r + 1) =
      PermutationWreathProduct (iteratedCyclicWreath p r) (Multiplicative (ZMod p)) (ZMod p) :=
  rfl

section GeomSum

/-- Geometric series identity `(p - 1) * (∑ k ∈ Finset.range r, p ^ k) = p ^ r - 1` for `1 ≤ p`. -/
theorem sub_one_mul_geom_sum_eq {p : ℕ} (hp : 1 ≤ p) (r : ℕ) :
    (p - 1) * (∑ k ∈ Finset.range r, p ^ k) = p ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpow : 1 ≤ p ^ r := Nat.one_le_pow r p hp
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    zify [hp, hpow, le_trans hpow (Nat.le_mul_of_pos_right _ hp)]
    ring

/-- Quotient form of the geometric series `∑ k ∈ Finset.range r, p ^ k = (p ^ r - 1) / (p - 1)`
for `2 ≤ p`. -/
theorem geom_sum_eq_pow_sub_one_div {p : ℕ} (hp : 2 ≤ p) (r : ℕ) :
    ∑ k ∈ Finset.range r, p ^ k = (p ^ r - 1) / (p - 1) := by
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp
  rw [← sub_one_mul_geom_sum_eq (by omega) r, Nat.mul_div_cancel_left _ hpos]

end GeomSum

/-- Left-regular action of `Multiplicative (ZMod p)` on `ZMod p` is faithful for any `p : ℕ`. -/
private theorem faithfulSMul_multiplicative_zmod (p : ℕ) :
    FaithfulSMul (Multiplicative (ZMod p)) (ZMod p) :=
  ⟨fun {q₁ q₂} h ↦ Multiplicative.toAdd.injective (by
    have h0 : q₁.toAdd + 0 = q₂.toAdd + 0 := h 0
    simpa using h0)⟩

/-- Single-step imprimitive permutation embedding from `PermutationWreathProduct D Q X` into
`Equiv.Perm (X × Λ)` attached to a permutation representation `φ : D →* Equiv.Perm Λ`. -/
@[expose] def imprimitivePermHom {D Q X Λ : Type*} [Group D] [Group Q] [MulAction Q X]
    (φ : D →* Equiv.Perm Λ) :
    PermutationWreathProduct D Q X →* Equiv.Perm (X × Λ) where
  toFun w :=
    { toFun := fun x ↦ (w.right • x.1, φ (w.left (w.right • x.1)) x.2)
      invFun := fun y ↦ (w.right⁻¹ • y.1, (φ (w.left y.1))⁻¹ y.2)
      left_inv := fun x ↦ by
        ext
        · simp
        · simp
      right_inv := fun y ↦ by
        ext
        · simp
        · simp }
  map_one' := by ext x <;> simp
  map_mul' a b := by
    ext x
    · simp [mul_smul]
    · simp [mul_smul]

@[simp, grind =]
theorem imprimitivePermHom_apply {D Q X Λ : Type*} [Group D] [Group Q] [MulAction Q X]
    (φ : D →* Equiv.Perm Λ) (w : PermutationWreathProduct D Q X) (x : X × Λ) :
    imprimitivePermHom φ w x = (w.right • x.1, φ (w.left (w.right • x.1)) x.2) := rfl

/-- When `Q` acts faithfully on `X`, `Λ` is nonempty, and `φ : D →* Equiv.Perm Λ` is injective,
the imprimitive permutation homomorphism `imprimitivePermHom φ` is injective. -/
theorem imprimitivePermHom_injective {D Q X Λ : Type*} [Group D] [Group Q] [MulAction Q X]
    [FaithfulSMul Q X] [Nonempty Λ] {φ : D →* Equiv.Perm Λ} (hφ : Function.Injective φ) :
    Function.Injective (imprimitivePermHom (Q := Q) (X := X) φ) := by
  intro w z h
  have hright : w.right = z.right := by
    obtain ⟨l₀⟩ := ‹Nonempty Λ›
    refine eq_of_smul_eq_smul (α := X) fun x ↦ ?_
    simpa using congrArg Prod.fst (Equiv.congr_fun h (x, l₀))
  refine SemidirectProduct.ext (funext fun x ↦ hφ (Equiv.ext fun l ↦ ?_)) hright
  have heq := congrArg Prod.snd (Equiv.congr_fun h (w.right⁻¹ • x, l))
  have hw : w.right • (w.right⁻¹ • x) = x := smul_inv_smul w.right x
  have hz : z.right • (w.right⁻¹ • x) = x := hright ▸ hw
  simpa only [imprimitivePermHom_apply, hw, hz] using heq

section IteratedBasic

variable (p : ℕ) [NeZero p]

/-- Decidable equality on `iteratedCyclicWreath p r`. -/
instance instDecidableEqIteratedCyclicWreath :
    ∀ r : ℕ, DecidableEq (iteratedCyclicWreath p r)
  | 0 => @decEq PUnit.{1} inferInstance
  | r + 1 =>
    let _ : DecidableEq (iteratedCyclicWreath p r) := instDecidableEqIteratedCyclicWreath r
    @decEq
      (PermutationWreathProduct (iteratedCyclicWreath p r)
        (Multiplicative (ZMod p)) (ZMod p))
      inferInstance

/-- Finite-type instance on `iteratedCyclicWreath p r`. -/
instance instFintypeIteratedCyclicWreath :
    ∀ r : ℕ, Fintype (iteratedCyclicWreath p r)
  | 0 => (inferInstance : Fintype PUnit.{1})
  | r + 1 =>
    let _ : Fintype (iteratedCyclicWreath p r) := instFintypeIteratedCyclicWreath r
    Fintype.ofEquiv ((ZMod p → iteratedCyclicWreath p r) × Multiplicative (ZMod p))
      (SemidirectProduct.equivProd :
        PermutationWreathProduct (iteratedCyclicWreath p r)
          (Multiplicative (ZMod p)) (ZMod p) ≃ _).symm

/-- Unconditional cardinality of `iteratedCyclicWreath p r` for `p ≥ 1`:
`Fintype.card (iteratedCyclicWreath p r) = p ^ (∑ k ∈ Finset.range r, p ^ k)`. -/
theorem card_iteratedCyclicWreath_geom_sum (r : ℕ) :
    Fintype.card (iteratedCyclicWreath p r) = p ^ (∑ k ∈ Finset.range r, p ^ k) := by
  induction r with
  | zero => simp [iteratedCyclicWreath_zero]
  | succ r ih =>
    have hcard : Fintype.card (iteratedCyclicWreath p (r + 1)) =
        Fintype.card (iteratedCyclicWreath p r) ^ p * p := by
      rw [← Nat.card_eq_fintype_card, iteratedCyclicWreath_succ,
        _root_.TauCeti.PermutationWreathProduct.card, Nat.card_eq_fintype_card,
        Nat.card_zmod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hsum : (∑ k ∈ Finset.range r, p ^ k) * p + 1 = ∑ k ∈ Finset.range (r + 1), p ^ k := by
      rw [Finset.sum_range_succ' _ r, Finset.sum_mul]
      simp only [pow_succ, pow_zero]
    rw [hcard, ih, ← pow_mul, ← pow_succ, hsum]

/-- Full cardinality and geometric-series theorem for `iteratedCyclicWreath p r` when `2 ≤ p`:
`Fintype.card (iteratedCyclicWreath p r) = p ^ (∑ k ∈ Finset.range r, p ^ k)`,
`(p - 1) * (∑ k ∈ Finset.range r, p ^ k) = p ^ r - 1`, and
`Fintype.card (iteratedCyclicWreath p r) = p ^ ((p ^ r - 1) / (p - 1))`. -/
theorem card_iteratedCyclicWreath (hp : 2 ≤ p) (r : ℕ) :
    Fintype.card (iteratedCyclicWreath p r) = p ^ (∑ k ∈ Finset.range r, p ^ k) ∧
      (p - 1) * (∑ k ∈ Finset.range r, p ^ k) = p ^ r - 1 ∧
      Fintype.card (iteratedCyclicWreath p r) = p ^ ((p ^ r - 1) / (p - 1)) :=
  ⟨card_iteratedCyclicWreath_geom_sum p r,
    sub_one_mul_geom_sum_eq (by omega) r,
    by rw [card_iteratedCyclicWreath_geom_sum p r, geom_sum_eq_pow_sub_one_div hp r]⟩

/-! ### 2. Faithful imprimitive permutation embedding into `Equiv.Perm (Fin (p ^ r))` -/

/-- Canonical block-radix equivalence `ZMod p × Fin (p ^ r) ≃ Fin (p ^ (r + 1))`. -/
@[expose] def zmodProdFinPowEquiv (r : ℕ) : ZMod p × Fin (p ^ r) ≃ Fin (p ^ (r + 1)) :=
  ((ZMod.finEquiv p).toEquiv.symm.prodCongr (Equiv.refl (Fin (p ^ r)))).trans
    (finProdFinEquiv.trans (finCongr (by rw [pow_succ, mul_comm])))

/-- Faithful imprimitive permutation representation
`iteratedCyclicWreath p r →* Equiv.Perm (Fin (p ^ r))`. -/
@[expose] def iteratedCyclicWreathToPerm :
    ∀ r : ℕ, iteratedCyclicWreath p r →* Equiv.Perm (Fin (p ^ r))
  | 0 => (1 : iteratedCyclicWreath p 0 →* Equiv.Perm (Fin (p ^ 0)))
  | r + 1 =>
    (Equiv.permCongrHom (zmodProdFinPowEquiv p r)).toMonoidHom.comp
      (imprimitivePermHom (D := iteratedCyclicWreath p r)
        (Q := Multiplicative (ZMod p)) (X := ZMod p) (iteratedCyclicWreathToPerm r))

@[simp]
theorem iteratedCyclicWreathToPerm_zero :
    iteratedCyclicWreathToPerm p 0 =
      (1 : iteratedCyclicWreath p 0 →* Equiv.Perm (Fin (p ^ 0))) := rfl

/-- Unfolding identity for `iteratedCyclicWreathToPerm p (r + 1)` via `imprimitivePermHom`. -/
theorem iteratedCyclicWreathToPerm_succ (r : ℕ) :
    iteratedCyclicWreathToPerm p (r + 1) =
      (Equiv.permCongrHom (zmodProdFinPowEquiv p r)).toMonoidHom.comp
        (imprimitivePermHom (D := iteratedCyclicWreath p r)
          (Q := Multiplicative (ZMod p)) (X := ZMod p) (iteratedCyclicWreathToPerm p r)) := rfl

/-- `iteratedCyclicWreathToPerm p r` is injective for all `p ≥ 1` and `r : ℕ`. -/
theorem iteratedCyclicWreathToPerm_injective (r : ℕ) :
    Function.Injective (iteratedCyclicWreathToPerm p r) := by
  induction r with
  | zero =>
    intro a b _
    exact Subsingleton.elim (α := PUnit.{1}) a b
  | succ r ih =>
    let _ : FaithfulSMul (Multiplicative (ZMod p)) (ZMod p) :=
      faithfulSMul_multiplicative_zmod p
    have hpos : 0 < p ^ r := Nat.pow_pos (NeZero.pos p)
    let _ : Nonempty (Fin (p ^ r)) := ⟨⟨0, hpos⟩⟩
    rw [iteratedCyclicWreathToPerm_succ]
    exact (Equiv.permCongrHom (zmodProdFinPowEquiv p r)).injective.comp
      (imprimitivePermHom_injective ih)

end IteratedBasic

/-! ### 3. Base-`ℓ` block decomposition and Sylow `ℓ`-subgroups of symmetric groups -/

section DigitsAndLegendre

/-- Positional sum identity over `Fin (Nat.digits b d).length` for any base `b` and `d : ℕ`. -/
theorem sum_digits_mul_pow_eq (b d : ℕ) :
    ∑ r : Fin (Nat.digits b d).length, (Nat.digits b d)[r.val] * b ^ r.val = d := by
  have hmap : (List.mapIdx (fun i a ↦ a * b ^ i) (Nat.digits b d)).sum = d :=
    Nat.eq_mapIdx_digits_sum b d
  have hlen : (List.mapIdx (fun i a ↦ a * b ^ i) (Nat.digits b d)).length =
      (Nat.digits b d).length := List.length_mapIdx
  rw [← Fin.sum_univ_getElem (List.mapIdx (fun i a ↦ a * b ^ i) (Nat.digits b d))] at hmap
  rw [← Fin.sum_congr' (fun r : Fin (List.mapIdx (fun i a ↦ a * b ^ i) (Nat.digits b d)).length ↦
    (List.mapIdx (fun i a ↦ a * b ^ i) (Nat.digits b d))[r.val]) hlen.symm] at hmap
  simpa only [Fin.val_cast, List.getElem_mapIdx] using hmap

private lemma sum_digits_eq (b d : ℕ) :
    ∑ r : Fin (Nat.digits b d).length, (Nat.digits b d)[r.val] = (Nat.digits b d).sum :=
  Fin.sum_univ_getElem (Nat.digits b d)

/-- Legendre's digit-sum identity for `padicValNat ℓ d.factorial` when `ℓ` is prime:
`(ℓ - 1) * padicValNat ℓ d.factorial = d - (Nat.digits ℓ d).sum`. -/
theorem sub_one_mul_padicValNat_factorial_eq (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (d : ℕ) :
    (ℓ - 1) * padicValNat ℓ d.factorial = d - (Nat.digits ℓ d).sum := by
  rw [Nat.padicValNat_def, hℓ.out.sub_one_mul_multiplicity_factorial]

/-- Base-`ℓ` geometric-series expansion of `padicValNat ℓ d.factorial`:
`∑ r : Fin (Nat.digits ℓ d).length, (Nat.digits ℓ d)[r.1] * ((ℓ ^ r.1 - 1) / (ℓ - 1)) =
padicValNat ℓ d.factorial`. -/
theorem sum_digits_mul_geom_eq_padicValNat_factorial (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (d : ℕ) :
    ∑ r : Fin (Nat.digits ℓ d).length,
      (Nat.digits ℓ d)[r.val] * ((ℓ ^ r.val - 1) / (ℓ - 1)) =
      padicValNat ℓ d.factorial := by
  have hℓ2 : 2 ≤ ℓ := hℓ.out.two_le
  have hpos : 0 < ℓ - 1 := Nat.sub_pos_of_lt hℓ2
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [sub_one_mul_padicValNat_factorial_eq ℓ d, Finset.mul_sum]
  have hterm (r : Fin (Nat.digits ℓ d).length) :
      (ℓ - 1) * ((Nat.digits ℓ d)[r.val] * ((ℓ ^ r.val - 1) / (ℓ - 1))) =
        (Nat.digits ℓ d)[r.val] * ℓ ^ r.val - (Nat.digits ℓ d)[r.val] := by
    rw [← geom_sum_eq_pow_sub_one_div hℓ2 r.val, ← mul_assoc,
      mul_comm (ℓ - 1) (Nat.digits ℓ d)[r.val], mul_assoc,
      sub_one_mul_geom_sum_eq (by omega) r.val, mul_tsub, mul_one]
  simp_rw [hterm]
  have hsum :
      (∑ r : Fin (Nat.digits ℓ d).length,
        ((Nat.digits ℓ d)[r.val] * ℓ ^ r.val - (Nat.digits ℓ d)[r.val])) +
      ∑ r : Fin (Nat.digits ℓ d).length, (Nat.digits ℓ d)[r.val] =
      ∑ r : Fin (Nat.digits ℓ d).length, (Nat.digits ℓ d)[r.val] * ℓ ^ r.val := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ Nat.sub_add_cancel ?_
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos hℓ.out.pos)
  rw [sum_digits_eq ℓ d, sum_digits_mul_pow_eq ℓ d] at hsum
  omega

end DigitsAndLegendre

section SylowSymmetric

/-- Direct-product carrier of iterated cyclic wreath products indexed by the base-`ℓ` digits of
`d`: `∏_{r} W_{ℓ, r}^{a_r}`. -/
abbrev SylowWreathCarrier (ℓ : ℕ) [NeZero ℓ] (d : ℕ) : Type :=
  ∀ r : Fin (Nat.digits ℓ d).length,
    Fin (Nat.digits ℓ d)[r.val] → iteratedCyclicWreath ℓ r.val

/-- Canonical bijection from the disjoint union of `a_r` blocks of size `ℓ ^ r` onto `Fin d`. -/
@[expose] def digitsBlockEquiv (ℓ d : ℕ) :
    (Σ r : Fin (Nat.digits ℓ d).length, Fin (Nat.digits ℓ d)[r.val] × Fin (ℓ ^ r.val)) ≃ Fin d :=
  (Equiv.sigmaCongrRight fun _ ↦ finProdFinEquiv).trans
    (finSigmaFinEquiv.trans (finCongr (sum_digits_mul_pow_eq ℓ d)))

/-- Unrelabelled blockwise permutation homomorphism on the sigma-product of blocks. -/
@[expose] def sylowWreathSigmaHom (ℓ : ℕ) [NeZero ℓ] (d : ℕ) :
    SylowWreathCarrier ℓ d →*
      Equiv.Perm (Σ r : Fin (Nat.digits ℓ d).length,
        Fin (Nat.digits ℓ d)[r.val] × Fin (ℓ ^ r.val)) where
  toFun g :=
    Equiv.Perm.sigmaCongrRight fun r ↦
      Equiv.prodCongrRight fun i ↦ iteratedCyclicWreathToPerm ℓ r.val (g r i)
  map_one' := by
    apply Equiv.ext
    rintro ⟨r, i, x⟩
    simp [Equiv.Perm.sigmaCongrRight, Equiv.prodCongrRight]
  map_mul' a b := by
    apply Equiv.ext
    rintro ⟨r, i, x⟩
    simp [Equiv.Perm.sigmaCongrRight, Equiv.prodCongrRight]

@[simp]
theorem sylowWreathSigmaHom_apply (ℓ : ℕ) [NeZero ℓ] (d : ℕ)
    (g : SylowWreathCarrier ℓ d) (r : Fin (Nat.digits ℓ d).length)
    (i : Fin (Nat.digits ℓ d)[r.val]) (x : Fin (ℓ ^ r.val)) :
    sylowWreathSigmaHom ℓ d g ⟨r, i, x⟩ =
      ⟨r, i, iteratedCyclicWreathToPerm ℓ r.val (g r i) x⟩ := rfl

/-- `sylowWreathSigmaHom ℓ d` is injective for every `ℓ ≥ 1` and `d : ℕ`. -/
theorem sylowWreathSigmaHom_injective (ℓ : ℕ) [NeZero ℓ] (d : ℕ) :
    Function.Injective (sylowWreathSigmaHom ℓ d) := by
  intro a b h
  funext r i
  refine iteratedCyclicWreathToPerm_injective ℓ r.val (Equiv.ext fun x ↦ ?_)
  have hx := Equiv.congr_fun h ⟨r, i, x⟩
  simp only [sylowWreathSigmaHom_apply, Sigma.mk.inj_iff, heq_eq_eq, true_and, Prod.mk.injEq] at hx
  exact hx

/-- Blockwise permutation homomorphism embedding `SylowWreathCarrier ℓ d` into
`Equiv.Perm (Fin d)` via disjoint blocks of size `ℓ ^ r`. -/
@[expose] def sylowWreathToPerm (ℓ : ℕ) [NeZero ℓ] (d : ℕ) :
    SylowWreathCarrier ℓ d →* Equiv.Perm (Fin d) :=
  (Equiv.permCongrHom (digitsBlockEquiv ℓ d)).toMonoidHom.comp (sylowWreathSigmaHom ℓ d)

@[simp]
theorem sylowWreathToPerm_apply_digitsBlockEquiv (ℓ : ℕ) [NeZero ℓ] (d : ℕ)
    (g : SylowWreathCarrier ℓ d) (r : Fin (Nat.digits ℓ d).length)
    (i : Fin (Nat.digits ℓ d)[r.val]) (x : Fin (ℓ ^ r.val)) :
    sylowWreathToPerm ℓ d g (digitsBlockEquiv ℓ d ⟨r, i, x⟩) =
      digitsBlockEquiv ℓ d ⟨r, i, iteratedCyclicWreathToPerm ℓ r.val (g r i) x⟩ := by
  simp [sylowWreathToPerm]

/-- `sylowWreathToPerm ℓ d` is injective for every `ℓ ≥ 1` and `d : ℕ`. -/
theorem sylowWreathToPerm_injective (ℓ : ℕ) [NeZero ℓ] (d : ℕ) :
    Function.Injective (sylowWreathToPerm ℓ d) :=
  (Equiv.permCongrHom (digitsBlockEquiv ℓ d)).injective.comp (sylowWreathSigmaHom_injective ℓ d)

/-- The explicit block-product subgroup `∏_{r} W_{ℓ, r}^{a_r} ≤ Equiv.Perm (Fin d)` along the
base-`ℓ` digit expansion of `d`. -/
@[expose] def sylowWreathSubgroup (ℓ : ℕ) [NeZero ℓ] (d : ℕ) : Subgroup (Equiv.Perm (Fin d)) :=
  (sylowWreathToPerm ℓ d).range

/-- Definitional equality unfolding `sylowWreathSubgroup`. -/
theorem sylowWreathSubgroup_def (ℓ : ℕ) [NeZero ℓ] (d : ℕ) :
    sylowWreathSubgroup ℓ d = (sylowWreathToPerm ℓ d).range := rfl

@[grind =]
theorem mem_sylowWreathSubgroup_iff (ℓ : ℕ) [NeZero ℓ] (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    σ ∈ sylowWreathSubgroup ℓ d ↔ ∃ g : SylowWreathCarrier ℓ d, sylowWreathToPerm ℓ d g = σ :=
  Iff.rfl

/-- Canonical group isomorphism identifying the product of iterated cyclic wreath products with
`sylowWreathSubgroup ℓ d`. -/
@[expose] noncomputable def sylowWreathMulEquiv (ℓ : ℕ) [NeZero ℓ] (d : ℕ) :
    SylowWreathCarrier ℓ d ≃* sylowWreathSubgroup ℓ d :=
  MonoidHom.ofInjective (sylowWreathToPerm_injective ℓ d)

@[simp]
theorem coe_sylowWreathMulEquiv_apply (ℓ : ℕ) [NeZero ℓ] (d : ℕ)
    (g : SylowWreathCarrier ℓ d) :
    (sylowWreathMulEquiv ℓ d g : Equiv.Perm (Fin d)) = sylowWreathToPerm ℓ d g := rfl

@[simp]
theorem sylowWreathToPerm_sylowWreathMulEquiv_symm (ℓ : ℕ) [NeZero ℓ] (d : ℕ)
    (σ : sylowWreathSubgroup ℓ d) :
    sylowWreathToPerm ℓ d ((sylowWreathMulEquiv ℓ d).symm σ) = (σ : Equiv.Perm (Fin d)) :=
  MonoidHom.apply_ofInjective_symm (sylowWreathToPerm_injective ℓ d) σ

/-- Cardinality of `sylowWreathSubgroup ℓ d` equals `ℓ ^ padicValNat ℓ d.factorial` for prime
`ℓ`. -/
theorem card_sylowWreathSubgroup (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (d : ℕ) :
    Nat.card (sylowWreathSubgroup ℓ d) = ℓ ^ padicValNat ℓ d.factorial := by
  have hℓ2 : 2 ≤ ℓ := hℓ.out.two_le
  rw [← Nat.card_congr (sylowWreathMulEquiv ℓ d).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_pi]
  have hprod :
      (∏ r : Fin (Nat.digits ℓ d).length,
        Fintype.card (Fin (Nat.digits ℓ d)[r.val] → iteratedCyclicWreath ℓ r.val)) =
      ∏ r : Fin (Nat.digits ℓ d).length,
        ℓ ^ ((Nat.digits ℓ d)[r.val] * ((ℓ ^ r.val - 1) / (ℓ - 1))) := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Fintype.card_fun, Fintype.card_fin, (card_iteratedCyclicWreath ℓ hℓ2 r.val).2.2,
      ← pow_mul, mul_comm]
  rw [hprod, Finset.prod_pow_eq_pow_sum, sum_digits_mul_geom_eq_padicValNat_factorial ℓ d]

/-- Bundled `Sylow ℓ (Equiv.Perm (Fin d))` constructed from `sylowWreathSubgroup ℓ d`. -/
@[expose] def sylowWreath (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (d : ℕ) : Sylow ℓ (Equiv.Perm (Fin d)) :=
  Sylow.ofCard (sylowWreathSubgroup ℓ d) <| by
    rw [card_sylowWreathSubgroup ℓ d, Nat.card_perm, Nat.card_fin,
      Nat.factorization_def d.factorial hℓ.out, ← Nat.padicValNat_def]

@[simp, norm_cast]
theorem coe_sylowWreath (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ) :
    (sylowWreath ℓ d : Subgroup (Equiv.Perm (Fin d))) = sylowWreathSubgroup ℓ d := rfl

/-- `sylowWreathSubgroup ℓ d` is a Sylow `ℓ`-subgroup of `Equiv.Perm (Fin d)`. -/
theorem isSylow_sylowWreathSubgroup (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ) :
    ∃ P : Sylow ℓ (Equiv.Perm (Fin d)),
      (P : Subgroup (Equiv.Perm (Fin d))) = sylowWreathSubgroup ℓ d :=
  ⟨sylowWreath ℓ d, rfl⟩

end SylowSymmetric

end PermutationWreathProduct

/-! ### 4. Sylow index coprimality, integral Bézout combinations, and witnesses -/

/-- Integral Bézout identity for any finite family of natural numbers on a `Finset`:
`((s.gcd f : ℕ) : ℤ)` is an integral linear combination `∑ x ∈ s, b x * (f x : ℤ)` of `f`, and one
can choose `b` as a global function `α → ℤ`. -/
theorem Finset.exists_int_linear_comb_gcd {α : Type*} (s : Finset α) (f : α → ℕ) :
    ∃ b : α → ℤ, ∑ x ∈ s, b x * (f x : ℤ) = ((s.gcd f : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a t hat ih =>
    obtain ⟨c, hc⟩ := ih
    let u : ℤ := Nat.gcdA (f a) (t.gcd f)
    let v : ℤ := Nat.gcdB (f a) (t.gcd f)
    refine ⟨fun x ↦ if x = a then u else v * c x, ?_⟩
    rw [Finset.sum_insert hat]
    dsimp only
    have hhead : (if a = a then u else v * c a) = u := by simp
    have hrest :
        ∑ x ∈ t, (if x = a then u else v * c x) * (f x : ℤ) =
          v * ∑ x ∈ t, c x * (f x : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hne : x ≠ a := fun hxa ↦ hat (hxa ▸ hx)
      simp [hne, mul_assoc]
    rw [hhead, hrest, hc, Finset.gcd_insert]
    have hbez := Nat.gcd_eq_gcd_ab (f a) (t.gcd f)
    change u * (f a : ℤ) + v * ((t.gcd f : ℕ) : ℤ) = (Nat.gcd (f a) (t.gcd f) : ℤ)
    linarith

namespace PermutationWreathProduct

section SylowIndexCoprime

variable {G : Type*} [Group G] [Fintype G]

/-- Formula for the index `[G : P]` of any Sylow `ℓ`-subgroup `P : Sylow ℓ G` of a finite group:
`P.toSubgroup.index = Fintype.card G / ℓ ^ (Fintype.card G).factorization ℓ`. -/
theorem sylow_index_eq_card_div_pow_factorization {ℓ : ℕ} [Fact ℓ.Prime] (P : Sylow ℓ G) :
    P.toSubgroup.index = Fintype.card G / ℓ ^ (Fintype.card G).factorization ℓ := by
  have hmul : ℓ ^ (Fintype.card G).factorization ℓ * P.toSubgroup.index = Fintype.card G := by
    have hc : Nat.card P * P.toSubgroup.index = Fintype.card G := by
      rw [← Nat.card_eq_fintype_card]
      exact Subgroup.card_mul_index P.toSubgroup
    have hP : Nat.card P = ℓ ^ (Fintype.card G).factorization ℓ := by
      rw [← Nat.card_eq_fintype_card]
      exact P.card_eq_multiplicity
    rwa [hP] at hc
  have hpos : 0 < ℓ ^ (Fintype.card G).factorization ℓ :=
    Nat.pow_pos (Fact.out : ℓ.Prime).pos
  exact (Nat.div_eq_of_eq_mul_right hpos hmul.symm).symm

/-- For any nontrivial finite group `G` (`1 < Fintype.card G`) and any choice of Sylow subgroups
`P ℓ hℓ : Sylow ℓ G` as `ℓ` ranges over `(Fintype.card G).primeFactors`, the greatest common
divisor of the Sylow indices `[G : P_ℓ]` equals `1`. -/
theorem gcd_sylow_index_eq_one (hG : 1 < Fintype.card G)
    (P : ∀ ℓ, ℓ ∈ (Fintype.card G).primeFactors → Sylow ℓ G) :
    ((Fintype.card G).primeFactors.attach.gcd
      (fun ℓ ↦ (P ℓ.val ℓ.property).toSubgroup.index) : ℕ) = 1 := by
  suffices ∀ {d : ℕ},
      (∀ ℓ : {x // x ∈ (Fintype.card G).primeFactors}, d ∣ (P ℓ.val ℓ.property).toSubgroup.index) →
        d = 1 from
    this fun ℓ ↦ Finset.gcd_dvd (Finset.mem_attach _ ℓ)
  intro d hd
  by_contra hd1
  obtain ⟨q, hqprime, hqd⟩ := Nat.exists_prime_and_dvd hd1
  obtain ⟨p₀, hp₀prime, hp₀dvd⟩ := Nat.exists_prime_and_dvd hG.ne'
  have hp₀mem : p₀ ∈ (Fintype.card G).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp₀prime, hp₀dvd, Fintype.card_pos.ne'⟩
  have hqdvd_p₀ : q ∣ (P p₀ hp₀mem).toSubgroup.index :=
    hqd.trans (hd ⟨p₀, hp₀mem⟩)
  have hidx_dvd_card : (P p₀ hp₀mem).toSubgroup.index ∣ Fintype.card G := by
    rw [← Nat.card_eq_fintype_card]
    exact (P p₀ hp₀mem).toSubgroup.index_dvd_card
  have hqmem : q ∈ (Fintype.card G).primeFactors :=
    Nat.mem_primeFactors.mpr
      ⟨hqprime, hqdvd_p₀.trans hidx_dvd_card, Fintype.card_pos.ne'⟩
  have hqdvd_q : q ∣ (P q hqmem).toSubgroup.index :=
    hqd.trans (hd ⟨q, hqmem⟩)
  let _ : Fact q.Prime := ⟨hqprime⟩
  exact (P q hqmem).not_dvd_index hqdvd_q

/-- **Integral Bézout combination of Sylow indices**: for any finite group `G` with
`1 < Fintype.card G` and any family `P : ∀ ℓ, ℓ ∈ (Fintype.card G).primeFactors → Sylow ℓ G`,
there exist integers `b : ℕ → ℤ` such that
`∑ ℓ ∈ (Fintype.card G).primeFactors.attach, b ℓ.1 * ((P ℓ.1 ℓ.2).toSubgroup.index : ℤ) = 1`. -/
theorem exists_int_linear_comb_sylow_index (hG : 1 < Fintype.card G)
    (P : ∀ ℓ, ℓ ∈ (Fintype.card G).primeFactors → Sylow ℓ G) :
    ∃ b : ℕ → ℤ,
      ∑ ℓ ∈ (Fintype.card G).primeFactors.attach,
        b ℓ.val * ((P ℓ.val ℓ.property).toSubgroup.index : ℤ) = 1 := by
  obtain ⟨c, hc⟩ :=
    PaperLib.Finset.exists_int_linear_comb_gcd (Fintype.card G).primeFactors.attach
      (fun ℓ ↦ (P ℓ.val ℓ.property).toSubgroup.index)
  rw [gcd_sylow_index_eq_one hG P, Nat.cast_one] at hc
  refine ⟨fun n ↦ if hn : n ∈ (Fintype.card G).primeFactors then c ⟨n, hn⟩ else 0, ?_⟩
  refine (Finset.sum_congr rfl fun ℓ _ ↦ ?_).trans hc
  simp [ℓ.property]

end SylowIndexCoprime

section Witnesses

/-- Helper extracting `(720 : ℕ).factorization p` from an explicit coprime decomposition
`720 = p ^ k * m`. -/
private lemma factorization_720_of_pow_mul {p k m : ℕ} (hp : p.Prime)
    (heq : 720 = p ^ k * m) (hm : m ≠ 0) (hndvd : ¬ p ∣ m) :
    (720 : ℕ).factorization p = k := by
  have hp0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  rw [heq, Nat.factorization_mul hp0 hm, hp.factorization_pow, FunLike.coe_add, Pi.add_apply,
    Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]

/-- Concrete Sylow index computation and integral Bézout witness for $\mathfrak{S}_6$:
for any Sylow $2$-, $3$-, and $5$-subgroups $P_2, P_3, P_5$ of $\mathrm{Perm}(\mathrm{Fin}\,6)$,
their indices are $45$, $80$, and $144$, respectively, and $5 \cdot 45 - 80 - 144 = 1$. -/
private theorem sylow_index_perm_fin_six :
    let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    (∀ P₂ : Sylow 2 (Equiv.Perm (Fin 6)), P₂.toSubgroup.index = 45) ∧
      (∀ P₃ : Sylow 3 (Equiv.Perm (Fin 6)), P₃.toSubgroup.index = 80) ∧
      (∀ P₅ : Sylow 5 (Equiv.Perm (Fin 6)), P₅.toSubgroup.index = 144) ∧
      (5 * (45 : ℤ) - 80 - 144 = 1) := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcard : Fintype.card (Equiv.Perm (Fin 6)) = 720 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    decide
  have hf2 : (720 : ℕ).factorization 2 = 4 :=
    factorization_720_of_pow_mul (by decide) (by norm_num : 720 = 2 ^ 4 * 45)
      (by norm_num) (by decide)
  have hf3 : (720 : ℕ).factorization 3 = 2 :=
    factorization_720_of_pow_mul (by decide) (by norm_num : 720 = 3 ^ 2 * 80)
      (by norm_num) (by decide)
  have hf5 : (720 : ℕ).factorization 5 = 1 :=
    factorization_720_of_pow_mul (by decide) (by norm_num : 720 = 5 ^ 1 * 144)
      (by norm_num) (by decide)
  refine ⟨fun P₂ ↦ ?_, fun P₃ ↦ ?_, fun P₅ ↦ ?_, by norm_num⟩
  · rw [sylow_index_eq_card_div_pow_factorization, hcard, hf2]
    norm_num
  · rw [sylow_index_eq_card_div_pow_factorization, hcard, hf3]
    norm_num
  · rw [sylow_index_eq_card_div_pow_factorization, hcard, hf5]
    norm_num

/-- Positive concrete witnesses for iterated cyclic wreath products and block-product Sylow
subgroups: `iteratedCyclicWreath 2 2` has cardinality `8` ($D_4 \le \mathfrak{S}_4$),
`iteratedCyclicWreath 3 2` has cardinality `81` ($W_{3, 2} \le \mathfrak{S}_9$), and
`sylowWreathSubgroup 2 6` has cardinality `16` inside $\mathfrak{S}_6$. -/
private theorem iteratedCyclicWreath_positive_witnesses :
    let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
    Fintype.card (iteratedCyclicWreath 2 2) = 8 ∧
      Fintype.card (iteratedCyclicWreath 3 2) = 81 ∧
      Nat.card (sylowWreathSubgroup 2 6) = 16 := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [(card_iteratedCyclicWreath 2 (by decide) 2).2.2]
    norm_num
  · rw [(card_iteratedCyclicWreath 3 (by decide) 2).2.2]
    norm_num
  · have hv : padicValNat 2 (Nat.factorial 6) = 4 := by
      have hsub := sub_one_mul_padicValNat_factorial_eq 2 6
      have hdig : (Nat.digits 2 6).sum = 2 := by decide
      omega
    rw [card_sylowWreathSubgroup 2 6, hv]
    norm_num

/-- Hypothesis-sharpness witnesses for Sylow index coprimality:
(1) omitting a prime divisor in $\mathfrak{S}_6$ (retaining only $\ell = 2, 3$ with indices $45$
and $80$ while dropping $\ell = 5$) leaves $\gcd(45, 80) = 5 \neq 1$, so `1` is not an integral
linear combination of $45$ and $80$;
(2) dropping `1 < Fintype.card G` for a trivial group (for instance `Equiv.Perm (Fin 1)`) leaves
`(Fintype.card G).primeFactors` empty, so the sum over prime factors vanishes and cannot equal `1`.
-/
private theorem sylow_index_coprime_sharpness :
    (let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
     let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
     ∀ (P₂ : Sylow 2 (Equiv.Perm (Fin 6))) (P₃ : Sylow 3 (Equiv.Perm (Fin 6))),
       Nat.gcd P₂.toSubgroup.index P₃.toSubgroup.index = 5 ∧
       Nat.gcd P₂.toSubgroup.index P₃.toSubgroup.index ≠ 1 ∧
       ¬ ∃ a b : ℤ,
         a * (P₂.toSubgroup.index : ℤ) + b * (P₃.toSubgroup.index : ℤ) = 1) ∧
      ((Fintype.card (Equiv.Perm (Fin 1))).primeFactors = ∅ ∧
        ∀ (P : ∀ ℓ, ℓ ∈ (Fintype.card (Equiv.Perm (Fin 1))).primeFactors →
            Sylow ℓ (Equiv.Perm (Fin 1))) (b : ℕ → ℤ),
          ∑ ℓ ∈ (Fintype.card (Equiv.Perm (Fin 1))).primeFactors.attach,
            b ℓ.val * ((P ℓ.val ℓ.property).toSubgroup.index : ℤ) ≠ 1) := by
  obtain ⟨h2, h3, _, _⟩ := sylow_index_perm_fin_six
  refine ⟨fun P₂ P₃ ↦ ?_, ?_⟩
  · rw [h2 P₂, h3 P₃]
    refine ⟨by decide, by decide, ?_⟩
    rintro ⟨a, b, hab⟩
    norm_cast at hab
    omega
  · have hemp : (Fintype.card (Equiv.Perm (Fin 1))).primeFactors = ∅ := by
      rw [Fintype.card_perm, Fintype.card_fin]
      exact Nat.primeFactors_one
    refine ⟨hemp, fun P b ↦ ?_⟩
    have hzero :
        ∑ ℓ ∈ (Fintype.card (Equiv.Perm (Fin 1))).primeFactors.attach,
          b ℓ.val * ((P ℓ.val ℓ.property).toSubgroup.index : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
      exfalso
      exact Finset.notMem_empty ℓ.val (hemp ▸ ℓ.property)
    rw [hzero]
    decide

end Witnesses

end PermutationWreathProduct

end PaperLib
