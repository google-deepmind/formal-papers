module

public import PaperLib.Algebra.Lie.FilippovAlgebra.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Nijenhuis Operators and Deformed Filippov Brackets

Theory of Nijenhuis operators and deformed `n`-ary brackets on Filippov (`n`-Lie) algebras over an
arbitrary commutative ring `R`. Given an `R`-linear endomorphism `N : Module.End R L` of a
`FilippovAlgebra R n L`, the `j`-subset brackets `nijenhuisSubsetBracket R n N j` sum all `j`-slot
insertions of `N` into `bracket R`, and the `iteratedNijenhuisBracket R n N j` family is defined
recursively by alternating subtraction of `N ∘ₗ iteratedNijenhuisBracket R n N (j - 1)`. When `N`
satisfies `IsNijenhuis R n N`, nilpotent scalar extension to `R[u] / (u ^ (2n - 1))` proves that
`iteratedNijenhuisBracket R n N (n - 1)` satisfies the `n`-ary Filippov identity without any
invertibility assumptions on `R`, equipping `NijenhuisDeformed R n L N` with a `FilippovAlgebra`
structure for which `N` is a `FilippovHom` into `L`.

## Main declarations
- `Algebra.FilippovAlgebra.nijenhuisSubsetBracket`,
  `Algebra.FilippovAlgebra.nijenhuisSubsetBracket_zero`,
  `Algebra.FilippovAlgebra.nijenhuisSubsetBracket_one`,
  `Algebra.FilippovAlgebra.nijenhuisSubsetBracket_self`
- `Algebra.FilippovAlgebra.iteratedNijenhuisBracket`,
  `Algebra.FilippovAlgebra.iteratedNijenhuisBracket_one`
- `Algebra.FilippovAlgebra.IsNijenhuis`, `Algebra.FilippovAlgebra.isNijenhuis_id`,
  `Algebra.FilippovAlgebra.isNijenhuis_smul_id`, `Algebra.FilippovAlgebra.isNijenhuis_zero`,
  `Algebra.FilippovAlgebra.isNijenhuis_prodMap_iff`, `Algebra.FilippovAlgebra.IsNijenhuis.prodMap`
- `Algebra.FilippovAlgebra.iteratedNijenhuisBracket_filippov`,
  `Algebra.FilippovAlgebra.nijenhuisDeformedFilippovAlgebra`,
  `Algebra.FilippovAlgebra.NijenhuisDeformed`, `Algebra.FilippovAlgebra.nijenhuisDeformedHom`,
  `Algebra.FilippovAlgebra.detProdProjNijenhuis`,
  `Algebra.FilippovAlgebra.exists_nijenhuisDeformed_bracket_ne_zero`

## References

* Shuai Hou, Yunhe Sheng, *Reynolds $n$-Lie algebras and NS-$n$-Lie algebras*, arXiv:2108.04407
  (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct Polynomial

namespace Algebra.FilippovAlgebra

/-! ### 1. Subset Brackets, Iterated Nijenhuis Brackets, and Nijenhuis Operators -/

section Definitions
variable (R : Type*) (n : ℕ) {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [FilippovAlgebra R n L] (N : Module.End R L)

private theorem subsetBracket_sum_eq_zero_of_eq (j : ℕ) (x : Fin n → L) {a b : Fin n}
    (hx : x a = x b) (hab : a ≠ b) :
    ∑ s ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      bracket R (fun i ↦ if i ∈ s then N (x i) else x i) = 0 := by
  let τ : Equiv.Perm (Fin n) := Equiv.swap a b
  have hxτ (i : Fin n) : x (τ i) = x i := by
    rcases eq_or_ne i a with rfl | hia
    · simp [τ, hx.symm]
    · rcases eq_or_ne i b with rfl | hib
      · simp [τ, hx]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne hia hib]
  let y (s : Finset (Fin n)) : Fin n → L := fun i ↦ if i ∈ s then N (x i) else x i
  have hy_swap (s : Finset (Fin n)) : y (s.map τ.toEmbedding) = y s ∘ τ := by
    ext i
    have hmem : (i ∈ s.map τ.toEmbedding) ↔ τ i ∈ s := by
      rw [Finset.mem_map_equiv]
      simp [τ]
    simp only [y, Function.comp_apply, hxτ i, hmem]
  refine Finset.sum_involution (fun s _ ↦ s.map τ.toEmbedding) ?_ ?_ ?_ ?_
  · intro s _
    change bracket R (y s) + bracket R (y (s.map τ.toEmbedding)) = 0
    rw [hy_swap s, bracket_swap R (y s) hab, add_neg_cancel]
  · intro s _ hne hfix
    apply hne
    have hab_mem : a ∈ s ↔ b ∈ s := by
      have h1 : b ∈ s.map τ.toEmbedding ↔ b ∈ s := by rw [hfix]
      rw [Finset.mem_map_equiv] at h1
      simpa [τ] using h1
    refine bracket_eq_zero_of_eq R (y s) ?_ hab
    simp only [y, hx, hab_mem]
  · intro s hs
    rw [Finset.mem_powersetCard] at hs ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hs.2]⟩
  · intro s _
    ext i
    simp [τ]

/-- Alternating `n`-ary map summing `bracket R` over all `j`-element subsets of `Fin n` on which
`N : Module.End R L` is applied. -/
def nijenhuisSubsetBracket (j : ℕ) : L [⋀^Fin n]→ₗ[R] L where
  toMultilinearMap :=
    ∑ s ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      (bracket R).toMultilinearMap.compLinearMap fun i ↦ if i ∈ s then N else LinearMap.id
  map_eq_zero_of_eq' x a b hx hab := by
    change (∑ s ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      (bracket R).toMultilinearMap.compLinearMap
        (fun i ↦ if i ∈ s then N else LinearMap.id)) x = 0
    rw [sum_apply]
    have hterm (s : Finset (Fin n)) :
        ((bracket R).toMultilinearMap.compLinearMap
          (fun i ↦ if i ∈ s then N else LinearMap.id)) x =
        bracket R (fun i ↦ if i ∈ s then N (x i) else x i) := by
      rw [MultilinearMap.compLinearMap_apply, AlternatingMap.coe_multilinearMap]
      congr 1; ext i; split_ifs <;> rfl
    simp_rw [hterm]
    exact subsetBracket_sum_eq_zero_of_eq R n N j x hx hab

/-- Definitional characterization of `FilippovAlgebra.nijenhuisSubsetBracket`. -/
theorem nijenhuisSubsetBracket_def (j : ℕ) :
    (nijenhuisSubsetBracket R n N j).toMultilinearMap =
      ∑ s ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        (bracket R).toMultilinearMap.compLinearMap fun i ↦ if i ∈ s then N else LinearMap.id :=
  by rfl

@[simp, grind =]
theorem nijenhuisSubsetBracket_apply (j : ℕ) (x : Fin n → L) :
    nijenhuisSubsetBracket R n N j x =
      ∑ s ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        bracket R (fun i ↦ if i ∈ s then N (x i) else x i) := by
  change (∑ s ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
    (bracket R).toMultilinearMap.compLinearMap (fun i ↦ if i ∈ s then N else LinearMap.id)) x = _
  rw [sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [MultilinearMap.compLinearMap_apply, AlternatingMap.coe_multilinearMap]
  congr 1; ext i; split_ifs <;> rfl

@[simp]
theorem nijenhuisSubsetBracket_zero :
    nijenhuisSubsetBracket R n N 0 = bracket R := by
  ext x
  simp

@[simp]
theorem nijenhuisSubsetBracket_one :
    nijenhuisSubsetBracket R n N 1 = N.alternatingDerivation (bracket R) := by
  ext x
  rw [nijenhuisSubsetBracket_apply, LinearMap.alternatingDerivation_apply,
    Finset.powersetCard_one, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; ext k
  rcases eq_or_ne k i with rfl | hki <;> simp [*]

@[simp]
theorem nijenhuisSubsetBracket_self :
    nijenhuisSubsetBracket R n N n = (bracket R).compLinearMap N := by
  ext x
  have hpow : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
    ext s
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hs ↦ Finset.eq_univ_of_card s (by simpa using hs), fun hs ↦ by simp [hs]⟩
  rw [nijenhuisSubsetBracket_apply, hpow, Finset.sum_singleton, AlternatingMap.compLinearMap_apply]
  congr 1; ext i; simp

/-- When `n < j`, there are no `j`-element subsets of `Fin n`, so the subset bracket is `0`. -/
theorem nijenhuisSubsetBracket_of_gt {j : ℕ} (hj : n < j) :
    nijenhuisSubsetBracket R n N j = 0 := by
  ext x
  rw [nijenhuisSubsetBracket_apply, zero_apply,
    Finset.powersetCard_eq_empty.mpr (by simpa using hj), Finset.sum_empty]

/-- Iterated Nijenhuis `n`-ary brackets `[x₁, …, xₙ]_N^j` defined recursively by `[…]_N^0 = […]`
and `[…]_N^{j+1} = S_{j+1}^N - N ∘ […]_N^j`. -/
def iteratedNijenhuisBracket : ℕ → L [⋀^Fin n]→ₗ[R] L
  | 0 => bracket R
  | j + 1 =>
    nijenhuisSubsetBracket R n N (j + 1) -
      N.compAlternatingMap (iteratedNijenhuisBracket j)

@[simp, grind =]
theorem iteratedNijenhuisBracket_zero :
    iteratedNijenhuisBracket R n N 0 = bracket R := by rfl

@[simp, grind =]
theorem iteratedNijenhuisBracket_succ (j : ℕ) :
    iteratedNijenhuisBracket R n N (j + 1) =
      nijenhuisSubsetBracket R n N (j + 1) -
        N.compAlternatingMap (iteratedNijenhuisBracket R n N j) := by rfl

/-- Explicit operator form of the first iterated Nijenhuis bracket. -/
theorem iteratedNijenhuisBracket_one :
    iteratedNijenhuisBracket R n N 1 =
      N.alternatingDerivation (bracket R) - N.compAlternatingMap (bracket R) := by
  simp

/-- Pointwise evaluation of the first iterated Nijenhuis bracket. -/
theorem iteratedNijenhuisBracket_one_apply (x : Fin n → L) :
    iteratedNijenhuisBracket R n N 1 x =
      (∑ i : Fin n, bracket R (Function.update x i (N (x i)))) - N (bracket R x) := by
  simp [LinearMap.alternatingDerivation_apply]

/-- An `R`-linear endomorphism `N : Module.End R L` of an `n`-ary Filippov algebra `L` is a
Nijenhuis operator if `[N x₁, …, N xₙ] = N ([x₁, …, xₙ]_N^{n-1})` for all `x : Fin n → L`. -/
def IsNijenhuis : Prop :=
  ∀ x : Fin n → L, bracket R (N ∘ x) = N (iteratedNijenhuisBracket R n N (n - 1) x)

/-- Definitional unfolding of `FilippovAlgebra.IsNijenhuis`. -/
theorem isNijenhuis_def :
    IsNijenhuis R n N =
      ∀ x : Fin n → L, bracket R (N ∘ x) = N (iteratedNijenhuisBracket R n N (n - 1) x) := by
  rfl

@[simp, grind =]
theorem isNijenhuis_iff :
    IsNijenhuis R n N ↔
      ∀ x : Fin n → L, bracket R (N ∘ x) = N (iteratedNijenhuisBracket R n N (n - 1) x) :=
  Iff.rfl

/-- Alternating-map equality characterization of `FilippovAlgebra.IsNijenhuis`. -/
theorem isNijenhuis_iff_compLinearMap_eq :
    IsNijenhuis R n N ↔
      (bracket R (n := n)).compLinearMap N =
        N.compAlternatingMap (iteratedNijenhuisBracket R n N (n - 1)) := by
  rw [AlternatingMap.ext_iff]
  exact forall_congr' fun x ↦ by simp [Function.comp_def]

end Definitions

/-! ### 2. Scalar Multiples, Zero, Identity, and Direct Products of Nijenhuis Operators -/

section Examples
variable {R : Type*} {n : ℕ} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [FilippovAlgebra R n L]

/-- Subset bracket of a scalar multiple `c • LinearMap.id` equals `n.choose j * c ^ j` times
`bracket R`. -/
theorem nijenhuisSubsetBracket_smul_id (c : R) (j : ℕ) :
    nijenhuisSubsetBracket R n (c • (LinearMap.id : Module.End R L)) j =
      ((n.choose j : R) * c ^ j) • bracket R := by
  ext x
  rw [nijenhuisSubsetBracket_apply, smul_apply]
  have hterm : ∀ s ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      bracket R (fun i ↦ if i ∈ s then (c • (LinearMap.id : Module.End R L)) (x i) else x i) =
        c ^ j • bracket R x := by
    intro s hs
    have hcard : s.card = j := (Finset.mem_powersetCard.mp hs).2
    have hfun : (fun i ↦ if i ∈ s then (c • (LinearMap.id : Module.End R L)) (x i) else x i) =
        fun i ↦ (if i ∈ s then c else 1) • x i := by
      ext i; split_ifs <;> simp
    rw [hfun]
    change (bracket R).toMultilinearMap (fun i ↦ (if i ∈ s then c else 1) • x i) = _
    rw [MultilinearMap.map_smul_univ, AlternatingMap.coe_multilinearMap]
    congr 1
    simp only [RingHom.id_apply]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.prod_const, hcard]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul R, smul_smul]

/-- For `1 ≤ n`, the `j`-th iterated Nijenhuis bracket of `c • LinearMap.id` equals
`(n - 1).choose j * c ^ j` times `bracket R`. -/
theorem iteratedNijenhuisBracket_smul_id (hn : 1 ≤ n) (c : R) (j : ℕ) :
    iteratedNijenhuisBracket R n (c • (LinearMap.id : Module.End R L)) j =
      (((n - 1).choose j : R) * c ^ j) • bracket R := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedNijenhuisBracket_succ, nijenhuisSubsetBracket_smul_id, ih]
    ext x
    simp only [sub_apply, LinearMap.compAlternatingMap_apply,
      smul_apply, LinearMap.smul_apply, LinearMap.id_apply]
    have hchoose : n.choose (j + 1) = (n - 1).choose j + (n - 1).choose (j + 1) := by
      rcases n with _ | m; · omega
      exact Nat.choose_succ_succ m j
    simp only [smul_smul, ← sub_smul]
    congr 1
    rw [hchoose, Nat.cast_add]
    ring

/-- The identity endomorphism is a Nijenhuis operator on every `n`-ary Filippov algebra. -/
theorem isNijenhuis_id : IsNijenhuis R n (LinearMap.id : Module.End R L) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · intro x; simp
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    intro x
    have hid := iteratedNijenhuisBracket_smul_id (L := L) hn (1 : R) (n - 1)
    rw [one_smul] at hid
    rw [hid]
    simp

/-- For `1 ≤ n`, every scalar multiple `c • LinearMap.id` is a Nijenhuis operator. -/
theorem isNijenhuis_smul_id (hn : 1 ≤ n) (c : R) :
    IsNijenhuis R n (c • (LinearMap.id : Module.End R L)) := by
  intro x
  rw [iteratedNijenhuisBracket_smul_id hn c (n - 1), Nat.choose_self, Nat.cast_one, one_mul]
  simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_apply, smul_smul]
  have hcomp : ((c • (LinearMap.id : Module.End R L)) ∘ x) = fun i ↦ c • x i := rfl
  rw [hcomp]
  change (bracket R).toMultilinearMap (fun i ↦ c • x i) = _
  rw [MultilinearMap.map_smul_univ, AlternatingMap.coe_multilinearMap, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have hexp : c * c ^ (n - 1) = c ^ n := by
    rcases n with _ | m; · omega
    simp [pow_succ']
  rw [hexp, RingHom.id_apply]

/-- For `1 ≤ n`, the zero endomorphism is a Nijenhuis operator. -/
theorem isNijenhuis_zero (hn : 1 ≤ n) : IsNijenhuis R n (0 : Module.End R L) := by
  simpa using isNijenhuis_smul_id (L := L) hn (0 : R)

end Examples

section Prod
variable {R : Type*} {n : ℕ} {L₁ L₂ : Type*} [CommRing R]
  [AddCommGroup L₁] [Module R L₁] [FilippovAlgebra R n L₁]
  [AddCommGroup L₂] [Module R L₂] [FilippovAlgebra R n L₂]

/-- First coordinate of `nijenhuisSubsetBracket` for a product endomorphism `N₁.prodMap N₂`. -/
theorem fst_nijenhuisSubsetBracket_prodMap (N₁ : Module.End R L₁) (N₂ : Module.End R L₂)
    (j : ℕ) (x : Fin n → L₁ × L₂) :
    (nijenhuisSubsetBracket R n (N₁.prodMap N₂) j x).1 =
      nijenhuisSubsetBracket R n N₁ j (Prod.fst ∘ x) := by
  rw [nijenhuisSubsetBracket_apply, nijenhuisSubsetBracket_apply, Prod.fst_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [fst_bracket]
  congr 1; ext i; by_cases hi : i ∈ s <;> simp [hi]

/-- Second coordinate of `nijenhuisSubsetBracket` for a product endomorphism `N₁.prodMap N₂`. -/
theorem snd_nijenhuisSubsetBracket_prodMap (N₁ : Module.End R L₁) (N₂ : Module.End R L₂)
    (j : ℕ) (x : Fin n → L₁ × L₂) :
    (nijenhuisSubsetBracket R n (N₁.prodMap N₂) j x).2 =
      nijenhuisSubsetBracket R n N₂ j (Prod.snd ∘ x) := by
  rw [nijenhuisSubsetBracket_apply, nijenhuisSubsetBracket_apply, Prod.snd_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [snd_bracket]
  congr 1; ext i; by_cases hi : i ∈ s <;> simp [hi]

@[simp]
theorem fst_iteratedNijenhuisBracket_prodMap (N₁ : Module.End R L₁) (N₂ : Module.End R L₂)
    (j : ℕ) (x : Fin n → L₁ × L₂) :
    (iteratedNijenhuisBracket R n (N₁.prodMap N₂) j x).1 =
      iteratedNijenhuisBracket R n N₁ j (Prod.fst ∘ x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedNijenhuisBracket_succ, iteratedNijenhuisBracket_succ]
    simp only [sub_apply, LinearMap.compAlternatingMap_apply, Prod.fst_sub,
      fst_nijenhuisSubsetBracket_prodMap, LinearMap.prodMap_apply, ih]

@[simp]
theorem snd_iteratedNijenhuisBracket_prodMap (N₁ : Module.End R L₁) (N₂ : Module.End R L₂)
    (j : ℕ) (x : Fin n → L₁ × L₂) :
    (iteratedNijenhuisBracket R n (N₁.prodMap N₂) j x).2 =
      iteratedNijenhuisBracket R n N₂ j (Prod.snd ∘ x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedNijenhuisBracket_succ, iteratedNijenhuisBracket_succ]
    simp only [sub_apply, LinearMap.compAlternatingMap_apply, Prod.snd_sub,
      snd_nijenhuisSubsetBracket_prodMap, LinearMap.prodMap_apply, ih]

/-- A product map `N₁.prodMap N₂` is Nijenhuis on `L₁ × L₂` iff both components are Nijenhuis. -/
theorem isNijenhuis_prodMap_iff {N₁ : Module.End R L₁} {N₂ : Module.End R L₂} :
    IsNijenhuis R n (N₁.prodMap N₂) ↔ IsNijenhuis R n N₁ ∧ IsNijenhuis R n N₂ := by
  constructor
  · intro h
    refine ⟨fun x₁ ↦ ?_, fun x₂ ↦ ?_⟩
    · have h1 := congrArg Prod.fst (h fun i ↦ (x₁ i, 0))
      simpa [Function.comp_def] using h1
    · have h2 := congrArg Prod.snd (h fun i ↦ (0, x₂ i))
      simpa [Function.comp_def] using h2
  · rintro ⟨h₁, h₂⟩ x
    refine Prod.ext ?_ ?_
    · simpa [Function.comp_def] using h₁ (Prod.fst ∘ x)
    · simpa [Function.comp_def] using h₂ (Prod.snd ∘ x)

/-- Product of two Nijenhuis operators is a Nijenhuis operator on the direct-product algebra. -/
theorem IsNijenhuis.prodMap {N₁ : Module.End R L₁} {N₂ : Module.End R L₂}
    (h₁ : IsNijenhuis R n N₁) (h₂ : IsNijenhuis R n N₂) :
    IsNijenhuis R n (N₁.prodMap N₂) :=
  isNijenhuis_prodMap_iff.mpr ⟨h₁, h₂⟩

end Prod

/-! ### 3. Deformation Theorem via Nilpotent Scalar Extension (`R[u] / (u ^ (2n - 1))`) -/

section DeformationProof

private noncomputable abbrev TruncIdeal (R : Type*) [CommRing R] (M : ℕ) : Ideal R[X] :=
  Ideal.span {Polynomial.X ^ M}

private abbrev TruncAlg (R : Type*) [CommRing R] (M : ℕ) : Type _ :=
  R[X] ⧸ TruncIdeal R M

private noncomputable def truncGen (R : Type*) [CommRing R] (M : ℕ) : TruncAlg R M :=
  Ideal.Quotient.mk (TruncIdeal R M) Polynomial.X

private theorem truncGen_pow_eq_zero (R : Type*) [CommRing R] (M : ℕ) :
    truncGen R M ^ M = 0 := by
  rw [truncGen, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

private noncomputable def truncCoeff (R : Type*) [CommRing R] {M : ℕ} (k : ℕ) (hk : k < M) :
    TruncAlg R M →ₗ[R] R where
  toFun q := Quotient.liftOn' q (fun p : R[X] ↦ p.coeff k) <| by
    intro a b hab
    have hmem : a - b ∈ TruncIdeal R M :=
      (Submodule.quotientRel_def (TruncIdeal R M)).mp hab
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have hsub : (a - b).coeff k = 0 := by
      rw [hc, Polynomial.coeff_X_pow_mul']
      exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt hk)
    rw [Polynomial.coeff_sub, sub_eq_zero] at hsub
    exact hsub
  map_add' q₁ q₂ := by
    refine Quotient.inductionOn₂ q₁ q₂ fun a b ↦ ?_
    exact Polynomial.coeff_add a b k
  map_smul' r q := by
    refine Quotient.inductionOn q fun a ↦ ?_
    exact AddMonoidAlgebra.coeff_smul_apply r a k

private theorem truncCoeff_pow (R : Type*) [CommRing R] {M : ℕ} (k : ℕ) (hk : k < M) (j : ℕ) :
    truncCoeff R k hk (truncGen R M ^ j) = if j = k then 1 else 0 := by
  have hmk : truncGen R M ^ j = Ideal.Quotient.mk (TruncIdeal R M) (Polynomial.X ^ j) := by
    rw [truncGen, ← map_pow]
  rw [hmk]
  change (Polynomial.X ^ j : R[X]).coeff k = if j = k then 1 else 0
  rw [Polynomial.coeff_X_pow]
  by_cases hjk : k = j <;> simp [hjk, eq_comm]

private noncomputable def truncProj {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {M : ℕ} (k : ℕ) (hk : k < M) : (TruncAlg R M ⊗[R] L) →ₗ[R] L :=
  (_root_.TensorProduct.lid R L).toLinearMap.comp ((truncCoeff R k hk).rTensor L)

private theorem truncProj_pow_tmul {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {M : ℕ} (k : ℕ) (hk : k < M) (j : ℕ) (v : L) :
    truncProj k hk ((truncGen R M ^ j) ⊗ₜ[R] v) = if j = k then v else 0 := by
  simp only [truncProj, LinearMap.comp_apply, LinearMap.rTensor_tmul,
    LinearEquiv.coe_toLinearMap, _root_.TensorProduct.lid_tmul, truncCoeff_pow]
  split_ifs <;> simp

private theorem one_add_mul_geom_neg {A : Type*} [Ring A] (a : A) (M : ℕ) (ha : a ^ M = 0) :
    (1 + a) * (∑ r ∈ Finset.range M, (-a) ^ r) = 1 ∧
      (∑ r ∈ Finset.range M, (-a) ^ r) * (1 + a) = 1 := by
  have hneg : (-a) ^ M = 0 := by
    rw [neg_eq_neg_one_mul, Commute.mul_pow (Commute.neg_one_left a), ha, mul_zero]
  have hl : ∀ m : ℕ, (1 + a) * (∑ r ∈ Finset.range m, (-a) ^ r) = 1 - (-a) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, add_mul, one_mul, pow_succ']
      rw [← neg_neg (a * (-a) ^ m), ← neg_mul]
      abel
  have hr : ∀ m : ℕ, (∑ r ∈ Finset.range m, (-a) ^ r) * (1 + a) = 1 - (-a) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, mul_add, mul_one, pow_succ]
      rw [← neg_neg ((-a) ^ m * a), ← mul_neg]
      abel
  exact ⟨by rw [hl M, hneg, sub_zero], by rw [hr M, hneg, sub_zero]⟩

private theorem bracket_q_pure {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {n : ℕ} [FilippovAlgebra R n L] (N : Module.End R L) (M : ℕ) (z : Fin n → L) :
    let u := truncGen R M
    bracket (TruncAlg R M) (fun i ↦ (1 : TruncAlg R M) ⊗ₜ[R] z i + u ⊗ₜ[R] N (z i)) =
      ∑ j ∈ Finset.range (n + 1), (u ^ j) ⊗ₜ[R] nijenhuisSubsetBracket R n N j z := by
  intro u
  have hadd : (fun i ↦ (1 : TruncAlg R M) ⊗ₜ[R] z i + u ⊗ₜ[R] N (z i)) =
      (fun i ↦ u ⊗ₜ[R] N (z i)) + (fun i ↦ (1 : TruncAlg R M) ⊗ₜ[R] z i) := by
    ext i; exact add_comm _ _
  rw [hadd]
  change (bracket (TruncAlg R M)).toMultilinearMap
    ((fun i ↦ u ⊗ₜ[R] N (z i)) + (fun i ↦ (1 : TruncAlg R M) ⊗ₜ[R] z i)) = _
  rw [MultilinearMap.map_add_univ]
  have hpiece (s : Finset (Fin n)) :
      (bracket (TruncAlg R M)).toMultilinearMap
        (s.piecewise (fun i ↦ u ⊗ₜ[R] N (z i)) (fun i ↦ (1 : TruncAlg R M) ⊗ₜ[R] z i)) =
        (u ^ s.card) ⊗ₜ[R] bracket R (fun i ↦ if i ∈ s then N (z i) else z i) := by
    have hp : s.piecewise (fun i ↦ u ⊗ₜ[R] N (z i)) (fun i ↦ (1 : TruncAlg R M) ⊗ₜ[R] z i) =
        fun i ↦ (if i ∈ s then u else 1) ⊗ₜ[R] (if i ∈ s then N (z i) else z i) := by
      ext i; by_cases hi : i ∈ s <;> simp [hi]
    rw [AlternatingMap.coe_multilinearMap, hp, bracket_tmul]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.prod_const]
  simp_rw [hpiece]
  have hmaps : ∀ s ∈ (Finset.univ : Finset (Finset (Fin n))),
      s.card ∈ Finset.range (n + 1) := fun s _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (s.card_le_univ.trans_eq (Fintype.card_fin n)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfib : {s ∈ (Finset.univ : Finset (Finset (Fin n))) | s.card = j} =
      Finset.powersetCard j Finset.univ := by
    ext s; simp [Finset.mem_powersetCard]
  rw [hfib, nijenhuisSubsetBracket_apply, TensorProduct.tmul_sum]
  exact Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_powersetCard.mp hs).2]

private theorem q_apply_telescoped {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {n : ℕ} (hn : 1 ≤ n) [FilippovAlgebra R n L] {N : Module.End R L} (hN : IsNijenhuis R n N)
    (M : ℕ) (z : Fin n → L) :
    let u := truncGen R M
    let NS : Module.End (TruncAlg R M) (TruncAlg R M ⊗[R] L) := N.baseChange (TruncAlg R M)
    let Q : Module.End (TruncAlg R M) (TruncAlg R M ⊗[R] L) := LinearMap.id + u • NS
    Q (∑ j ∈ Finset.range n, (u ^ j) ⊗ₜ[R] iteratedNijenhuisBracket R n N j z) =
      ∑ j ∈ Finset.range (n + 1), (u ^ j) ⊗ₜ[R] nijenhuisSubsetBracket R n N j z := by
  intro u NS Q
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn) with ⟨m, rfl⟩
  rw [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, map_sum, Finset.smul_sum]
  have hNS (j : ℕ) (v : L) : u • NS ((u ^ j) ⊗ₜ[R] v) = (u ^ (j + 1)) ⊗ₜ[R] N v := by
    simp [NS, TensorProduct.smul_tmul', pow_succ']
  simp_rw [hNS]
  have hl1 : (∑ j ∈ Finset.range (m + 1),
      (u ^ j) ⊗ₜ[R] iteratedNijenhuisBracket R (m + 1) N j z) =
      (∑ k ∈ Finset.range m,
        (u ^ (k + 1)) ⊗ₜ[R] iteratedNijenhuisBracket R (m + 1) N (k + 1) z) +
        (u ^ 0) ⊗ₜ[R] nijenhuisSubsetBracket R (m + 1) N 0 z := by
    rw [Finset.sum_range_succ' _ m, iteratedNijenhuisBracket_zero, nijenhuisSubsetBracket_zero]
  have hl2 : (∑ j ∈ Finset.range (m + 1),
      (u ^ (j + 1)) ⊗ₜ[R] N (iteratedNijenhuisBracket R (m + 1) N j z)) =
      (∑ k ∈ Finset.range m,
        (u ^ (k + 1)) ⊗ₜ[R] N (iteratedNijenhuisBracket R (m + 1) N k z)) +
        (u ^ (m + 1)) ⊗ₜ[R] nijenhuisSubsetBracket R (m + 1) N (m + 1) z := by
    have hNm : N (iteratedNijenhuisBracket R (m + 1) N m z) = bracket R (N ∘ z) := (hN z).symm
    rw [Finset.sum_range_succ _ m, hNm, nijenhuisSubsetBracket_self,
      AlternatingMap.compLinearMap_apply]
    rfl
  have hr : (∑ j ∈ Finset.range (m + 1 + 1),
      (u ^ j) ⊗ₜ[R] nijenhuisSubsetBracket R (m + 1) N j z) =
      ((∑ k ∈ Finset.range m,
        (u ^ (k + 1)) ⊗ₜ[R] nijenhuisSubsetBracket R (m + 1) N (k + 1) z) +
        (u ^ 0) ⊗ₜ[R] nijenhuisSubsetBracket R (m + 1) N 0 z) +
        (u ^ (m + 1)) ⊗ₜ[R] nijenhuisSubsetBracket R (m + 1) N (m + 1) z := by
    rw [Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ' _ m]
  have hmid : ∑ k ∈ Finset.range m,
        (u ^ (k + 1)) ⊗ₜ[R] iteratedNijenhuisBracket R (m + 1) N (k + 1) z +
      ∑ k ∈ Finset.range m,
        (u ^ (k + 1)) ⊗ₜ[R] N (iteratedNijenhuisBracket R (m + 1) N k z) =
      ∑ k ∈ Finset.range m,
        (u ^ (k + 1)) ⊗ₜ[R] nijenhuisSubsetBracket R (m + 1) N (k + 1) z := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← TensorProduct.tmul_add, iteratedNijenhuisBracket_succ, sub_apply,
      LinearMap.compAlternatingMap_apply, sub_add_cancel]
  rw [hl1, hl2, hr, ← hmid]
  abel

/-- If `N` is a Nijenhuis operator on an `n`-ary Filippov algebra `L` over any commutative ring
`R`, then `iteratedNijenhuisBracket R n N (n - 1)` satisfies the `n`-ary Filippov identity. -/
theorem iteratedNijenhuisBracket_filippov {R : Type*} {n : ℕ} {L : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] [FilippovAlgebra R n L] {N : Module.End R L}
    (hN : IsNijenhuis R n N) (x y : Fin n → L) (k : Fin n) :
    iteratedNijenhuisBracket R n N (n - 1)
        (Function.update x k (iteratedNijenhuisBracket R n N (n - 1) y)) =
      ∑ i : Fin n, iteratedNijenhuisBracket R n N (n - 1)
        (Function.update y i
          (iteratedNijenhuisBracket R n N (n - 1) (Function.update x k (y i)))) := by
  rcases lt_or_ge n 2 with hn2 | hn2
  · have hn1 : n - 1 = 0 := by omega
    simpa only [hn1, iteratedNijenhuisBracket_zero] using filippov R x y k
  · let M : ℕ := 2 * n - 1
    let u : TruncAlg R M := truncGen R M
    let NS : Module.End (TruncAlg R M) (TruncAlg R M ⊗[R] L) := N.baseChange (TruncAlg R M)
    let A : Module.End (TruncAlg R M) (TruncAlg R M ⊗[R] L) := u • NS
    have hAM : A ^ M = 0 := by
      rw [smul_pow, truncGen_pow_eq_zero R M, zero_smul]
    obtain ⟨hQ1, hQ2⟩ := one_add_mul_geom_neg A M hAM
    let Q : Module.End (TruncAlg R M) (TruncAlg R M ⊗[R] L) := 1 + A
    let Qinv : Module.End (TruncAlg R M) (TruncAlg R M ⊗[R] L) := ∑ r ∈ Finset.range M, (-A) ^ r
    let QEquiv : (TruncAlg R M ⊗[R] L) ≃ₗ[TruncAlg R M] (TruncAlg R M ⊗[R] L) :=
      LinearEquiv.ofLinearMap Q Qinv hQ1 hQ2
    let Bu : (TruncAlg R M ⊗[R] L) [⋀^Fin n]→ₗ[TruncAlg R M] (TruncAlg R M ⊗[R] L) :=
      @bracket (TruncAlg R M) n (TruncAlg R M ⊗[R] L) _ _ _ (ofLinearEquiv QEquiv.symm)
    let ι : (Fin n → L) → (Fin n → TruncAlg R M ⊗[R] L) := fun z i ↦ (1 : TruncAlg R M) ⊗ₜ[R] z i
    have hBu_pure (z : Fin n → L) :
        Bu (ι z) = ∑ j ∈ Finset.range n, (u ^ j) ⊗ₜ[R] iteratedNijenhuisBracket R n N j z := by
      have happ : Bu (ι z) = QEquiv.symm (bracket (TruncAlg R M) (QEquiv.symm.symm ∘ ι z)) :=
        ofLinearEquiv_bracket_apply QEquiv.symm (ι z)
      rw [happ, QEquiv.symm_symm]
      refine QEquiv.symm_apply_eq.mpr ?_
      have hQcomp : (⇑QEquiv ∘ ι z) =
          fun i ↦ (1 : TruncAlg R M) ⊗ₜ[R] z i + u ⊗ₜ[R] N (z i) := by
        ext i
        change (1 + A) ((1 : TruncAlg R M) ⊗ₜ[R] z i) = _
        simp [A, NS, TensorProduct.smul_tmul']
      rw [hQcomp]
      exact (bracket_q_pure N M z).trans (q_apply_telescoped (by omega : 1 ≤ n) hN M z).symm
    have hdeg : 2 * n - 2 < M := by omega
    let π : (TruncAlg R M ⊗[R] L) →ₗ[R] L := truncProj (2 * n - 2) hdeg
    have hπ_nested (w z : Fin n → L) (r : Fin n) :
        π (Bu (Function.update (ι w) r (Bu (ι z)))) =
          iteratedNijenhuisBracket R n N (n - 1)
            (Function.update w r (iteratedNijenhuisBracket R n N (n - 1) z)) := by
      have hsum : Bu (ι z) = ∑ b ∈ Finset.range n,
          (u ^ b) • ((1 : TruncAlg R M) ⊗ₜ[R] iteratedNijenhuisBracket R n N b z) := by
        rw [hBu_pure z]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp [TensorProduct.smul_tmul']
      rw [hsum, Bu.map_update_sum, map_sum]
      have hupd (v : L) :
          Function.update (ι w) r ((1 : TruncAlg R M) ⊗ₜ[R] v) = ι (Function.update w r v) := by
        ext i; rcases eq_or_ne i r with rfl | hir <;> simp [ι, *]
      have hterm : ∀ b ∈ Finset.range n,
          π (Bu (Function.update (ι w) r
            ((u ^ b) • ((1 : TruncAlg R M) ⊗ₜ[R] iteratedNijenhuisBracket R n N b z)))) =
            if b = n - 1 then
              iteratedNijenhuisBracket R n N (n - 1)
                (Function.update w r (iteratedNijenhuisBracket R n N b z))
            else 0 := by
        intro b hb_mem
        have hlt_b : b < n := Finset.mem_range.mp hb_mem
        rw [Bu.map_update_smul, hupd, hBu_pure, Finset.smul_sum, map_sum]
        have hinner (a : ℕ) :
            π ((u ^ b) • ((u ^ a) ⊗ₜ[R] iteratedNijenhuisBracket R n N a
              (Function.update w r (iteratedNijenhuisBracket R n N b z)))) =
              if a + b = 2 * n - 2 then
                iteratedNijenhuisBracket R n N a
                  (Function.update w r (iteratedNijenhuisBracket R n N b z))
              else 0 := by
          have hsmul : (u ^ b) • ((u ^ a) ⊗ₜ[R] iteratedNijenhuisBracket R n N a
              (Function.update w r (iteratedNijenhuisBracket R n N b z))) =
              (u ^ (a + b)) ⊗ₜ[R] iteratedNijenhuisBracket R n N a
                (Function.update w r (iteratedNijenhuisBracket R n N b z)) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, ← pow_add, add_comm]
          rw [hsmul]
          exact truncProj_pow_tmul (2 * n - 2) hdeg (a + b) _
        simp_rw [hinner]
        split_ifs with hb
        · subst hb
          rw [Finset.sum_eq_single (n - 1)]
          · exact ite_eq_left_iff.mpr fun hne ↦ absurd (by omega) hne
          · intro a ha hne
            have hlt_a : a < n := Finset.mem_range.mp ha
            exact ite_eq_right_iff.mpr fun heq ↦ absurd (by omega) hne
          · intro hmem
            exact absurd (Finset.mem_range.mpr (by omega)) hmem
        · refine Finset.sum_eq_zero fun a ha ↦ ?_
          have hlt_a : a < n := Finset.mem_range.mp ha
          exact ite_eq_right_iff.mpr fun heq ↦ absurd (by omega) hb
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      exact ite_eq_left_iff.mpr fun hmem ↦
        absurd (Finset.mem_range.mpr (by omega : n - 1 < n)) hmem
    have hfil := @filippov (TruncAlg R M) n (TruncAlg R M ⊗[R] L) _ _ _
      (ofLinearEquiv QEquiv.symm) (ι x) (ι y) k
    change Bu (Function.update (ι x) k (Bu (ι y))) =
      ∑ i : Fin n, Bu (Function.update (ι y) i (Bu (Function.update (ι x) k (ι y i)))) at hfil
    have hπ_fil := congrArg π hfil
    rw [hπ_nested x y k, map_sum] at hπ_fil
    rw [hπ_fil]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hupd_xy : Function.update (ι x) k (ι y i) = ι (Function.update x k (y i)) := by
      ext j; rcases eq_or_ne j k with rfl | hjk <;> simp [ι, *]
    rw [hupd_xy, hπ_nested y (Function.update x k (y i)) i]

end DeformationProof

/-! ### 4. Deformed Filippov Algebra Wrapper (`NijenhuisDeformed`) and Homomorphism -/

section DeformedAlgebra

/-- Deformed `n`-ary `FilippovAlgebra` structure on `L` induced by a Nijenhuis operator `N`, with
bracket `iteratedNijenhuisBracket R n N (n - 1)`. -/
@[instance_reducible]
def nijenhuisDeformedFilippovAlgebra {R : Type*} {n : ℕ} {L : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] [FilippovAlgebra R n L] {N : Module.End R L}
    (hN : IsNijenhuis R n N) : FilippovAlgebra R n L where
  bracket := iteratedNijenhuisBracket R n N (n - 1)
  filippov_top := iteratedNijenhuisBracket_filippov hN

/-- Bracket evaluation on `nijenhuisDeformedFilippovAlgebra hN`. -/
theorem nijenhuisDeformedFilippovAlgebra_bracket_apply {R : Type*} {n : ℕ} {L : Type*}
    [CommRing R] [AddCommGroup L] [Module R L] [FilippovAlgebra R n L] {N : Module.End R L}
    (hN : IsNijenhuis R n N) (x : Fin n → L) :
    @bracket R n L _ _ _ (nijenhuisDeformedFilippovAlgebra hN) x =
      iteratedNijenhuisBracket R n N (n - 1) x := by rfl

/-- Wrapper equipping an `n`-ary Filippov algebra `L` with the Nijenhuis-deformed `n`-ary bracket
`iteratedNijenhuisBracket R n N (n - 1)`. -/
structure NijenhuisDeformed (R : Type*) (n : ℕ) (L : Type*)
    [CommRing R] [AddCommGroup L] [Module R L] (N : Module.End R L) where
  /-- Wrap an element of `L` in `NijenhuisDeformed R n L N`. -/
  ofModule ::
  /-- Underlying element of `L`. -/
  val : L

namespace NijenhuisDeformed
section Structure
variable {R : Type*} {n : ℕ} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  {N : Module.End R L}

@[ext]
theorem ext {a b : NijenhuisDeformed R n L N} (h : a.val = b.val) : a = b := by
  cases a; cases b; exact congrArg _ h

/-- Additive commutative group structure on `NijenhuisDeformed R n L N`. -/
instance : AddCommGroup (NijenhuisDeformed R n L N) :=
  { add := fun a b ↦ ⟨a.val + b.val⟩, zero := ⟨0⟩, neg := fun a ↦ ⟨-a.val⟩,
    sub := fun a b ↦ ⟨a.val - b.val⟩, nsmul := fun k a ↦ ⟨k • a.val⟩,
    zsmul := fun k a ↦ ⟨k • a.val⟩, add_assoc := fun _ _ _ ↦ ext (add_assoc _ _ _),
    zero_add := fun _ ↦ ext (zero_add _), add_zero := fun _ ↦ ext (add_zero _),
    nsmul_zero := fun _ ↦ ext (zero_smul ℕ _), nsmul_succ := fun _ _ ↦ ext (succ_nsmul _ _),
    zsmul_zero' := fun _ ↦ ext (zero_smul ℤ _),
    zsmul_succ' := fun _ _ ↦ ext (SubNegMonoid.zsmul_succ' _ _),
    zsmul_neg' := fun _ _ ↦ ext (SubNegMonoid.zsmul_neg' _ _),
    neg_add_cancel := fun _ ↦ ext (neg_add_cancel _),
    sub_eq_add_neg := fun _ _ ↦ ext (sub_eq_add_neg _ _), add_comm := fun _ _ ↦ ext (add_comm _ _) }

/-- `R`-module structure on `NijenhuisDeformed R n L N`. -/
instance : Module R (NijenhuisDeformed R n L N) :=
  { smul := fun c a ↦ ⟨c • a.val⟩, one_smul := fun _ ↦ ext (one_smul R _),
    mul_smul := fun _ _ _ ↦ ext (mul_smul _ _ _), smul_zero := fun _ ↦ ext (smul_zero _),
    smul_add := fun _ _ _ ↦ ext (smul_add _ _ _), add_smul := fun _ _ _ ↦ ext (add_smul _ _ _),
    zero_smul := fun _ ↦ ext (zero_smul R _) }

@[simp] theorem val_zero : (0 : NijenhuisDeformed R n L N).val = 0 := by rfl

@[simp] theorem val_add (a b : NijenhuisDeformed R n L N) : (a + b).val = a.val + b.val := by rfl

@[simp] theorem val_neg (a : NijenhuisDeformed R n L N) : (-a).val = -a.val := by rfl

@[simp] theorem val_sub (a b : NijenhuisDeformed R n L N) : (a - b).val = a.val - b.val := by rfl

@[simp] theorem val_smul (c : R) (a : NijenhuisDeformed R n L N) : (c • a).val = c • a.val := by
  rfl

variable (R n L N) in
/-- Canonical `R`-linear equivalence identifying `L` with `NijenhuisDeformed R n L N`. -/
def linearEquiv : L ≃ₗ[R] NijenhuisDeformed R n L N :=
  { toFun := ofModule, invFun := val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem linearEquiv_apply (x : L) : linearEquiv R n L N x = ⟨x⟩ := by rfl

@[simp]
theorem linearEquiv_symm_apply (x : NijenhuisDeformed R n L N) :
    (linearEquiv R n L N).symm x = x.val := by rfl

variable (R n N) in
/-- `FilippovAlgebra` instance on `NijenhuisDeformed R n L N` when `[Fact (IsNijenhuis R n N)]`. -/
instance instFilippovAlgebra [FilippovAlgebra R n L] [hN : Fact (IsNijenhuis R n N)] :
    FilippovAlgebra R n (NijenhuisDeformed R n L N) :=
  let _ : FilippovAlgebra R n L := nijenhuisDeformedFilippovAlgebra hN.out
  ofLinearEquiv (linearEquiv R n L N)

variable (R n N) in
@[simp, grind =]
theorem val_bracket [FilippovAlgebra R n L] [Fact (IsNijenhuis R n N)]
    (x : Fin n → NijenhuisDeformed R n L N) :
    (bracket R x).val = iteratedNijenhuisBracket R n N (n - 1) (val ∘ x) := by rfl

variable (R n N) in
@[simp, grind =]
theorem bracket_ofModule [FilippovAlgebra R n L] [Fact (IsNijenhuis R n N)]
    (x : Fin n → L) :
    bracket R (ofModule (R := R) (n := n) (N := N) ∘ x) =
      ⟨iteratedNijenhuisBracket R n N (n - 1) x⟩ := by rfl

end Structure
end NijenhuisDeformed

/-- Every Nijenhuis operator `N` defines a homomorphism of `n`-ary Filippov algebras from the
Nijenhuis-deformed algebra `NijenhuisDeformed R n L N` to the original algebra `L`. -/
def nijenhuisDeformedHom (R : Type*) (n : ℕ) (L : Type*) [CommRing R] [AddCommGroup L]
    [Module R L] [FilippovAlgebra R n L] (N : Module.End R L)
    [hN : Fact (IsNijenhuis R n N)] :
    FilippovHom R n (NijenhuisDeformed R n L N) L where
  toLinearMap := N.comp (NijenhuisDeformed.linearEquiv R n L N).symm.toLinearMap
  map_bracket' x := (hN.out (NijenhuisDeformed.val ∘ x)).symm

/-- Definitional characterization of `FilippovAlgebra.nijenhuisDeformedHom`. -/
theorem nijenhuisDeformedHom_def (R : Type*) (n : ℕ) (L : Type*) [CommRing R] [AddCommGroup L]
    [Module R L] [FilippovAlgebra R n L] (N : Module.End R L) [Fact (IsNijenhuis R n N)] :
    (nijenhuisDeformedHom R n L N).toLinearMap =
      N.comp (NijenhuisDeformed.linearEquiv R n L N).symm.toLinearMap := by rfl

@[simp, grind =]
theorem nijenhuisDeformedHom_apply (R : Type*) (n : ℕ) (L : Type*) [CommRing R] [AddCommGroup L]
    [Module R L] [FilippovAlgebra R n L] (N : Module.End R L) [Fact (IsNijenhuis R n N)]
    (x : NijenhuisDeformed R n L N) :
    nijenhuisDeformedHom R n L N x = N x.val := by rfl

end DeformedAlgebra

/-! ### 5. Concrete Non-Scalar Non-Abelian Determinant Witness -/

section Witness
variable (R : Type*) (n : ℕ) [CommRing R]

/-- Projection endomorphism `id × 0` on `DetFilippov R n × DetFilippov R n`, serving as a
non-scalar Nijenhuis operator with non-abelian deformed bracket. -/
def detProdProjNijenhuis : Module.End R (DetFilippov R n × DetFilippov R n) :=
  (LinearMap.id : Module.End R (DetFilippov R n)).prodMap 0

/-- Definitional unfolding of `FilippovAlgebra.detProdProjNijenhuis`. -/
theorem detProdProjNijenhuis_def :
    detProdProjNijenhuis R n = (LinearMap.id : Module.End R (DetFilippov R n)).prodMap 0 := by rfl

@[simp, grind =]
theorem detProdProjNijenhuis_apply (p : DetFilippov R n × DetFilippov R n) :
    detProdProjNijenhuis R n p = (p.1, 0) := by rfl

/-- For `1 ≤ n`, `detProdProjNijenhuis R n` is a Nijenhuis operator on
`DetFilippov R n × DetFilippov R n`. -/
theorem isNijenhuis_detProdProjNijenhuis (hn : 1 ≤ n) :
    IsNijenhuis R n (detProdProjNijenhuis R n) := by
  rw [detProdProjNijenhuis_def]
  exact isNijenhuis_id.prodMap (isNijenhuis_zero hn)

/-- Over a nontrivial commutative ring `R`, `detProdProjNijenhuis R n` is not a scalar multiple of
the identity endomorphism. -/
theorem detProdProjNijenhuis_not_smul_id [Nontrivial R] (c : R) :
    detProdProjNijenhuis R n ≠ c • LinearMap.id := by
  intro h
  let e₀ : DetFilippov R n := DetFilippov.ofPi R n (Pi.single 0 1)
  have h1 := congrArg (fun f ↦ DetFilippov.toPi R n (f (e₀, e₀)).1 0) h
  have h2 := congrArg (fun f ↦ DetFilippov.toPi R n (f (e₀, e₀)).2 0) h
  simp only [detProdProjNijenhuis_apply, LinearMap.smul_apply, LinearMap.id_apply, Prod.smul_fst,
    Prod.smul_snd, map_smul, map_zero, Pi.smul_apply, Pi.zero_apply, e₀, DetFilippov.toPi_ofPi,
    Pi.single_eq_same, smul_eq_mul, mul_one] at h1 h2
  exact one_ne_zero (h1.trans h2.symm)

/-- Over any nontrivial commutative ring `R` and `1 ≤ n`, the Nijenhuis-deformed bracket induced by
`detProdProjNijenhuis R n` on `DetFilippov R n × DetFilippov R n` is non-zero (non-abelian). -/
theorem exists_nijenhuisDeformed_bracket_ne_zero [Nontrivial R] (hn : 1 ≤ n) :
    let _ : Fact (IsNijenhuis R n (detProdProjNijenhuis R n)) :=
      ⟨isNijenhuis_detProdProjNijenhuis R n hn⟩
    ∃ x : Fin n → NijenhuisDeformed R n (DetFilippov R n × DetFilippov R n)
      (detProdProjNijenhuis R n), bracket R x ≠ 0 := by
  let _ : Fact (IsNijenhuis R n (detProdProjNijenhuis R n)) :=
    ⟨isNijenhuis_detProdProjNijenhuis R n hn⟩
  obtain ⟨u, hu⟩ := DetFilippov.exists_bracket_ne_zero R n
  refine ⟨fun i ↦ ⟨(u i, 0)⟩, fun h ↦ hu ?_⟩
  have hfst := congrArg (fun z ↦ z.val.1) h
  simp only [NijenhuisDeformed.val_bracket, NijenhuisDeformed.val_zero, Prod.fst_zero,
    detProdProjNijenhuis_def, fst_iteratedNijenhuisBracket_prodMap] at hfst
  have hid := iteratedNijenhuisBracket_smul_id (L := DetFilippov R n) hn (1 : R) (n - 1)
  rw [one_smul, Nat.choose_self, Nat.cast_one, one_pow, mul_one, one_smul] at hid
  rw [hid] at hfst
  exact hfst

end Witness

end Algebra.FilippovAlgebra
