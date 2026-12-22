module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Characteristic-Free and Modular Hard Lefschetz on Graded Boolean Algebras

This module establishes the characteristic-free and modular Hard Lefschetz kernel theorems on the
graded Boolean (squarefree) algebra `A_r = (K[x]/(x^2))^{\otimes r}`, modeled as functions
`Finset (Fin r) → K`, via an inductive Clebsch–Gordan Jordan-chain decomposition.

## Main declarations

* `LinearAlgebra.SymplecticLefschetz.BooleanAlg`,
  `LinearAlgebra.SymplecticLefschetz.degSubmodule`,
  `LinearAlgebra.SymplecticLefschetz.lefschetzOp`: the graded Boolean algebra on `r` generators and
  its degree-`+1` Lefschetz multiplication operator.
* `LinearAlgebra.SymplecticLefschetz.lefschetzOp_mem_degSubmodule`,
  `LinearAlgebra.SymplecticLefschetz.lefschetzOp_pow_mem_degSubmodule`,
  `LinearAlgebra.SymplecticLefschetz.lefschetzOp_pow_apply`,
  `LinearAlgebra.SymplecticLefschetz.lefschetzOp_pow_prime_eq_zero`: degree grading, explicit
  factorial expansion of powers of `lefschetzOp`, and prime-power vanishing in characteristic `p`.
* `LinearAlgebra.SymplecticLefschetz.lefschetzOp_injective_of_charZero`,
  `LinearAlgebra.SymplecticLefschetz.lefschetzOp_eq_zero_of_charP_of_lt`,
  `LinearAlgebra.SymplecticLefschetz.mem_range_lefschetzOp_pow_of_charP`: Hard Lefschetz
  injectivity in characteristic `0` and modular kernel characterization in characteristic `p`.

## References

* Tyler J. Evans, Alice Fialowski, Yong Yang, *On the cohomology of restricted Heisenberg Lie
  algebras*, arXiv:2402.14249 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace LinearAlgebra.SymplecticLefschetz

/-! ### Part 1: Graded Boolean Algebra and Clebsch–Gordan Chain Decomposition -/

section BooleanAlgebra

/-- The graded Boolean (squarefree) algebra `(K[x]/(x^2))^{\otimes r}`, modeled as functions on
subsets of `Fin r`. -/
abbrev BooleanAlg (K : Type u) (r : ℕ) : Type u := Finset (Fin r) → K

/-- The degree-`d` homogeneous submodule of `BooleanAlg K r`, consisting of functions supported on
subsets of cardinality `d`. -/
def degSubmodule (K : Type u) [CommRing K] (r d : ℕ) : Submodule K (BooleanAlg K r) where
  carrier := {f | ∀ I : Finset (Fin r), I.card ≠ d → f I = 0}
  add_mem' {f g} hf hg I hI := by simp [hf I hI, hg I hI]
  zero_mem' _ _ := rfl
  smul_mem' c {f} hf I hI := by simp [hf I hI]

/-- Membership characterization for `degSubmodule`. -/
@[simp]
theorem mem_degSubmodule {K : Type u} [CommRing K] {r d : ℕ} {f : BooleanAlg K r} :
    f ∈ degSubmodule K r d ↔ ∀ I : Finset (Fin r), I.card ≠ d → f I = 0 :=
  Iff.rfl

/-- The degree-`+1` Lefschetz operator on `BooleanAlg K r`, corresponding to multiplication by
`x_0 + ⋯ + x_{r-1}` on basis elements `δ_J`. -/
def lefschetzOp (K : Type u) [CommRing K] (r : ℕ) : BooleanAlg K r →ₗ[K] BooleanAlg K r where
  toFun f I := ∑ i ∈ I, f (I.erase i)
  map_add' f g := by ext I; simp [Finset.sum_add_distrib]
  map_smul' c f := by ext I; simp [Finset.mul_sum]

/-- Pointwise evaluation formula for `lefschetzOp`. -/
@[simp]
theorem lefschetzOp_apply {K : Type u} [CommRing K] {r : ℕ} (f : BooleanAlg K r)
    (I : Finset (Fin r)) :
    lefschetzOp K r f I = ∑ i ∈ I, f (I.erase i) := by
  rfl

/-- `lefschetzOp` maps degree-`d` homogeneous elements into degree `d + 1`. -/
theorem lefschetzOp_mem_degSubmodule {K : Type u} [CommRing K] {r d : ℕ} {f : BooleanAlg K r}
    (hf : f ∈ degSubmodule K r d) :
    lefschetzOp K r f ∈ degSubmodule K r (d + 1) := by
  intro I hI
  rw [lefschetzOp_apply]
  refine Finset.sum_eq_zero fun i hi ↦ hf (I.erase i) ?_
  rw [Finset.card_erase_of_mem hi]
  have hpos : 0 < I.card := Finset.card_pos.mpr ⟨i, hi⟩
  omega

/-- The `k`-th power of `lefschetzOp` maps degree-`d` homogeneous elements into degree `d + k`. -/
theorem lefschetzOp_pow_mem_degSubmodule {K : Type u} [CommRing K] {r d : ℕ} (k : ℕ)
    {f : BooleanAlg K r} (hf : f ∈ degSubmodule K r d) :
    (lefschetzOp K r ^ k) f ∈ degSubmodule K r (d + k) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ← Nat.add_assoc]
    exact lefschetzOp_mem_degSubmodule ih

/-- Explicit factorial expansion of the `k`-th iterate of `lefschetzOp`. -/
theorem lefschetzOp_pow_apply {K : Type u} [CommRing K] {r : ℕ} (k : ℕ) (f : BooleanAlg K r)
    (I : Finset (Fin r)) :
    (lefschetzOp K r ^ k) f I =
      ∑ s ∈ I.powersetCard k, k.factorial • f (I \ s) := by
  induction k generalizing I with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, lefschetzOp_apply]
    simp_rw [ih]
    have hsigma :
        ∑ i ∈ I, ∑ s ∈ (I.erase i).powersetCard k, k.factorial • f ((I.erase i) \ s) =
          ∑ p ∈ I.sigma fun i ↦ (I.erase i).powersetCard k,
            k.factorial • f ((I.erase p.1) \ p.2) :=
      (Finset.sum_sigma I (fun i ↦ (I.erase i).powersetCard k)
        (fun p ↦ k.factorial • f ((I.erase p.1) \ p.2))).symm
    have hsum :
        ∑ p ∈ I.sigma fun i ↦ (I.erase i).powersetCard k,
            k.factorial • f ((I.erase p.1) \ p.2) =
          ∑ t ∈ I.powersetCard (k + 1), ∑ _i ∈ t, k.factorial • f (I \ t) := by
      refine (Finset.sum_nbij'
        (s := I.sigma fun i ↦ (I.erase i).powersetCard k)
        (t := (I.powersetCard (k + 1)).sigma fun t ↦ t)
        (f := fun p ↦ k.factorial • f ((I.erase p.1) \ p.2))
        (g := fun q ↦ k.factorial • f (I \ q.1))
        (fun p ↦ ⟨insert p.1 p.2, p.1⟩)
        (fun q ↦ ⟨q.2, q.1.erase q.2⟩) ?_ ?_ ?_ ?_ ?_).trans ?_
      · intro ⟨i, s⟩ h
        simp only [Finset.mem_sigma, Finset.mem_powersetCard] at h ⊢
        rcases h with ⟨hi, hs, hcard⟩
        have his : i ∉ s := fun hmem ↦ (Finset.mem_erase.mp (hs hmem)).1 rfl
        refine ⟨⟨Finset.insert_subset hi (hs.trans (Finset.erase_subset i I)), ?_⟩,
          Finset.mem_insert_self i s⟩
        rw [Finset.card_insert_of_notMem his, hcard]
      · intro ⟨t, i⟩ h
        simp only [Finset.mem_sigma, Finset.mem_powersetCard] at h ⊢
        rcases h with ⟨⟨ht, hcard⟩, hit⟩
        refine ⟨ht hit, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hne, hxt⟩
          exact Finset.mem_erase.mpr ⟨hne, ht hxt⟩
        · rw [Finset.card_erase_of_mem hit, hcard]
          simp
      · intro ⟨i, s⟩ h
        simp only [Finset.mem_sigma, Finset.mem_powersetCard] at h
        have his : i ∉ s := fun hmem ↦ (Finset.mem_erase.mp (h.2.1 hmem)).1 rfl
        ext <;> simp [Finset.erase_insert his]
      · intro ⟨t, i⟩ h
        simp only [Finset.mem_sigma, Finset.mem_powersetCard] at h
        ext <;> simp [Finset.insert_erase h.2]
      · intro ⟨i, s⟩ _
        congr 2
        ext x
        simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, and_assoc, not_or,
          and_left_comm]
      · simp [Finset.sum_sigma]
    rw [hsigma, hsum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.sum_const, (Finset.mem_powersetCard.mp ht).2, smul_smul, Nat.factorial_succ]

/-- In characteristic `p` (with `p` prime), the `p`-th power of `lefschetzOp` vanishes. -/
theorem lefschetzOp_pow_prime_eq_zero {K : Type u} [CommRing K] (p : ℕ) [hp : Fact p.Prime]
    [CharP K p] (r : ℕ) :
    lefschetzOp K r ^ p = 0 := by
  refine LinearMap.ext fun f ↦ funext fun I ↦ ?_
  rw [lefschetzOp_pow_apply, LinearMap.zero_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [nsmul_eq_mul, (CharP.cast_eq_zero_iff K p p.factorial).mpr
    (Nat.dvd_factorial hp.out.pos le_rfl), zero_mul]

/-! #### Inductive Clebsch–Gordan Jordan-chain decomposition -/

private noncomputable def splitEquiv (K : Type u) [CommRing K] (r : ℕ) :
    BooleanAlg K (r + 1) ≃ₗ[K] BooleanAlg K r × BooleanAlg K r where
  toFun f :=
    (fun J ↦ f (J.map Fin.castSuccEmb),
     fun J ↦ f (insert (Fin.last r) (J.map Fin.castSuccEmb)))
  invFun p I :=
    if Fin.last r ∈ I then
      p.2 ((I.erase (Fin.last r)).preimage Fin.castSuccEmb.toFun
        Fin.castSuccEmb.injective.injOn)
    else
      p.1 (I.preimage Fin.castSuccEmb.toFun Fin.castSuccEmb.injective.injOn)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    ext I
    by_cases hlast : Fin.last r ∈ I
    · simp only [hlast, ↓reduceIte]
      congr 1
      ext x
      simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply]
      constructor
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · exact hlast
        · exact (Finset.mem_erase.mp hy).2
      · intro hx
        by_cases hxr : x = Fin.last r
        · exact Or.inl hxr
        · refine Or.inr ⟨x.castPred hxr, Finset.mem_erase.mpr ⟨?_, ?_⟩,
            Fin.castSucc_castPred x hxr⟩
          · simpa [Fin.castSucc_castPred] using hxr
          · simpa [Fin.castSucc_castPred] using hx
    · simp only [hlast, ↓reduceIte]
      congr 1
      ext x
      simp only [Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        have hxr : x ≠ Fin.last r := fun h ↦ hlast (h ▸ hx)
        refine ⟨x.castPred hxr, ?_, Fin.castSucc_castPred x hxr⟩
        simpa [Fin.castSucc_castPred] using hx
  right_inv p := by
    rcases p with ⟨f₀, f₁⟩
    ext J
    · have hnot : Fin.last r ∉ J.map Fin.castSuccEmb := by
        simp [Fin.castSucc_ne_last]
      simp only [hnot, ↓reduceIte]
      congr 1
      ext x
      simp
    · simp only [Finset.mem_insert_self, ↓reduceIte]
      have hnot : Fin.last r ∉ J.map Fin.castSuccEmb := by
        simp [Fin.castSucc_ne_last]
      rw [Finset.erase_insert hnot]
      congr 1
      ext x
      simp

private theorem splitEquiv_symm_mem_degSubmodule {K : Type u} [CommRing K] {r d : ℕ}
    {f₀ f₁ : BooleanAlg K r} (h₀ : f₀ ∈ degSubmodule K r d)
    (h₁ : ∀ I : Finset (Fin r), I.card + 1 ≠ d → f₁ I = 0) :
    (splitEquiv K r).symm (f₀, f₁) ∈ degSubmodule K (r + 1) d := by
  intro I hI
  change (if Fin.last r ∈ I then _ else _) = 0
  split_ifs with hlast
  · refine h₁ _ ?_
    have hcard :
        ((I.erase (Fin.last r)).preimage Fin.castSuccEmb.toFun
          Fin.castSuccEmb.injective.injOn).card = I.card - 1 := by
      have himg :
          (((I.erase (Fin.last r)).preimage Fin.castSuccEmb.toFun
            Fin.castSuccEmb.injective.injOn).map Fin.castSuccEmb) = I.erase (Fin.last r) := by
        ext x
        simp only [Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hx
          have hxr : x ≠ Fin.last r := (Finset.mem_erase.mp hx).1
          refine ⟨x.castPred hxr, ?_, Fin.castSucc_castPred x hxr⟩
          simpa [Fin.castSucc_castPred] using hx
      rw [← Finset.card_map Fin.castSuccEmb, himg, Finset.card_erase_of_mem hlast]
    have hpos : 0 < I.card := Finset.card_pos.mpr ⟨Fin.last r, hlast⟩
    omega
  · refine h₀ _ ?_
    have himg :
        ((I.preimage Fin.castSuccEmb.toFun Fin.castSuccEmb.injective.injOn).map
          Fin.castSuccEmb) = I := by
      ext x
      simp only [Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · intro hx
        have hxr : x ≠ Fin.last r := fun h ↦ hlast (h ▸ hx)
        refine ⟨x.castPred hxr, ?_, Fin.castSucc_castPred x hxr⟩
        simpa [Fin.castSucc_castPred] using hx
    rw [← Finset.card_map Fin.castSuccEmb, himg]
    exact hI

private def prodOp (K : Type u) [CommRing K] (r : ℕ) :
    BooleanAlg K r × BooleanAlg K r →ₗ[K] BooleanAlg K r × BooleanAlg K r where
  toFun p := (lefschetzOp K r p.1, lefschetzOp K r p.2 + p.1)
  map_add' p q := by
    ext I
    · simp [Finset.sum_add_distrib]
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
      ring
  map_smul' c p := by
    ext I
    · simp [Finset.mul_sum]
    · simp only [Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        map_smul, RingHom.id_apply]
      ring

private theorem splitEquiv_lefschetzOp {K : Type u} [CommRing K] (r : ℕ)
    (f : BooleanAlg K (r + 1)) :
    splitEquiv K r (lefschetzOp K (r + 1) f) = prodOp K r (splitEquiv K r f) := by
  ext J
  · change ∑ i ∈ J.map Fin.castSuccEmb, f ((J.map Fin.castSuccEmb).erase i) =
      ∑ j ∈ J, f ((J.erase j).map Fin.castSuccEmb)
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    ext x
    simp only [Finset.mem_erase, Finset.mem_map, Fin.castSuccEmb_apply]
    constructor
    · rintro ⟨hne, y, hy, rfl⟩
      exact ⟨y, ⟨fun h ↦ hne (congrArg Fin.castSucc h), hy⟩, rfl⟩
    · rintro ⟨y, ⟨hne, hy⟩, rfl⟩
      exact ⟨fun h ↦ hne (Fin.castSucc_inj.mp h), y, hy, rfl⟩
  · have hnot : Fin.last r ∉ J.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
    change ∑ i ∈ insert (Fin.last r) (J.map Fin.castSuccEmb),
        f ((insert (Fin.last r) (J.map Fin.castSuccEmb)).erase i) =
      (∑ j ∈ J, f (insert (Fin.last r) ((J.erase j).map Fin.castSuccEmb))) +
        f (J.map Fin.castSuccEmb)
    rw [Finset.sum_insert hnot, Finset.erase_insert hnot, add_comm, Finset.sum_map]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
    constructor
    · rintro ⟨hne, rfl | ⟨y, hy, rfl⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨y, ⟨fun h ↦ hne (congrArg Fin.castSucc h), hy⟩, rfl⟩
    · rintro (rfl | ⟨y, ⟨hne, hy⟩, rfl⟩)
      · exact ⟨(Fin.castSucc_ne_last j).symm, Or.inl rfl⟩
      · exact ⟨fun h ↦ hne (Fin.castSucc_inj.mp h), Or.inr ⟨y, hy, rfl⟩⟩

private theorem splitEquiv_lefschetzOp_pow {K : Type u} [CommRing K] (r n : ℕ)
    (f : BooleanAlg K (r + 1)) :
    splitEquiv K r ((lefschetzOp K (r + 1) ^ n) f) =
      (prodOp K r ^ n) (splitEquiv K r f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, splitEquiv_lefschetzOp, ih,
      pow_succ', mul_apply_eq_comp]

private theorem prodOp_pow_apply {K : Type u} [CommRing K] (r : ℕ) (n : ℕ)
    (x y : BooleanAlg K r) :
    (prodOp K r ^ n) (x, y) =
      ((lefschetzOp K r ^ n) x,
       (lefschetzOp K r ^ n) y +
         if n = 0 then 0 else (n : K) • (lefschetzOp K r ^ (n - 1)) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    change (lefschetzOp K r ((lefschetzOp K r ^ n) x),
      lefschetzOp K r ((lefschetzOp K r ^ n) y +
        if n = 0 then 0 else (n : K) • (lefschetzOp K r ^ (n - 1)) x) +
      (lefschetzOp K r ^ n) x) = _
    refine Prod.ext (by rw [pow_succ', mul_apply_eq_comp]) ?_
    cases n with
    | zero =>
      simp [pow_succ']
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, map_add, map_smul]
      rw [← mul_apply_eq_comp, ← pow_succ', ← mul_apply_eq_comp, ← pow_succ']
      simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_assoc]

private structure GradedChain (K : Type u) [CommRing K] (r : ℕ) where
  startDeg : ℕ
  len : ℕ
  gen : BooleanAlg K r
  gen_mem : gen ∈ degSubmodule K r startDeg
  pow_len_eq_zero : (lefschetzOp K r ^ len) gen = 0

private def ValidChain (cap : Option ℕ) (r a k : ℕ) : Prop :=
  match cap with
  | none => k = 0 ∨ 2 * a + (k - 1) = r
  | some p => k = 0 ∨ k = p ∨ (k < p ∧ 2 * a + (k - 1) = r)

private def evalChains {K : Type u} [CommRing K] {r : ℕ} {ι : Type} [Fintype ι]
    (c : ι → GradedChain K r) :
    ((i : ι) → Fin (c i).len → K) →ₗ[K] BooleanAlg K r where
  toFun α := ∑ i : ι, ∑ j : Fin (c i).len, α i j • (lefschetzOp K r ^ (j : ℕ)) (c i).gen
  map_add' α β := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' s α := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

private structure ChainDecomp (K : Type u) [CommRing K] (cap : Option ℕ) (r : ℕ) where
  idx : Type
  fintypeIdx : Fintype idx
  chain : idx → GradedChain K r
  valid : ∀ i, ValidChain cap r (chain i).startDeg (chain i).len
  bijective : Function.Bijective (@evalChains K _ r idx fintypeIdx chain)

private theorem nat_cast_ne_zero_of_cap {K : Type u} [Field K] {cap : Option ℕ}
    (hcap : match cap with | none => CharZero K | some p => p.Prime ∧ CharP K p)
    {k : ℕ} (hk0 : 0 < k) (hkp : ∀ p, cap = some p → k < p) :
    (k : K) ≠ 0 := by
  cases cap with
  | none =>
    have : CharZero K := hcap
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk0)
  | some p =>
    have : CharP K p := hcap.2
    intro hzero
    have hdvd : p ∣ k := (CharP.cast_eq_zero_iff K p k).mp hzero
    exact Nat.not_lt_of_ge (Nat.le_of_dvd hk0 hdvd) (hkp p rfl)

private noncomputable def stepPairChains {K : Type u} [Field K] {cap : Option ℕ}
    (hcap : match cap with | none => CharZero K | some p => p.Prime ∧ CharP K p)
    {r : ℕ} (c : GradedChain K r) :
    Bool → GradedChain K (r + 1) :=
  let := Classical.decEq (Option ℕ)
  if hz : c.len = 0 then
    fun _ ↦
      { startDeg := c.startDeg
        len := 0
        gen := 0
        gen_mem := Submodule.zero_mem _
        pow_len_eq_zero := by simp }
  else if hfull : cap = some c.len then
    fun b ↦
      if b then
        { startDeg := c.startDeg + 1
          len := c.len
          gen := (splitEquiv K r).symm (0, c.gen)
          gen_mem := splitEquiv_symm_mem_degSubmodule (Submodule.zero_mem _)
            (fun I hI ↦ c.gen_mem I (by omega))
          pow_len_eq_zero := by
            apply (splitEquiv K r).injective
            rw [splitEquiv_lefschetzOp_pow, LinearEquiv.apply_symm_apply, prodOp_pow_apply,
              map_zero, map_zero, c.pow_len_eq_zero]
            simp }
      else
        { startDeg := c.startDeg
          len := c.len
          gen := (splitEquiv K r).symm (c.gen, 0)
          gen_mem := splitEquiv_symm_mem_degSubmodule c.gen_mem (fun _ _ ↦ rfl)
          pow_len_eq_zero := by
            apply (splitEquiv K r).injective
            rw [splitEquiv_lefschetzOp_pow, LinearEquiv.apply_symm_apply, prodOp_pow_apply,
              map_zero, c.pow_len_eq_zero, map_zero]
            cases cap with
            | none => cases hfull
            | some p =>
              injection hfull with hpeq
              subst hpeq
              have : CharP K c.len := hcap.2
              simp [CharP.cast_eq_zero] }
  else
    fun b ↦
      if b then
        { startDeg := c.startDeg + 1
          len := c.len - 1
          gen := (splitEquiv K r).symm
            (lefschetzOp K r c.gen, -(((c.len - 1 : ℕ) : K) • c.gen))
          gen_mem := splitEquiv_symm_mem_degSubmodule (lefschetzOp_mem_degSubmodule c.gen_mem)
            (fun I hI ↦ by
              simp [c.gen_mem I (by omega)])
          pow_len_eq_zero := by
            apply (splitEquiv K r).injective
            rw [splitEquiv_lefschetzOp_pow, LinearEquiv.apply_symm_apply, prodOp_pow_apply,
              map_zero]
            by_cases hk1 : c.len = 1
            · have h1 : lefschetzOp K r c.gen = 0 := by simpa [hk1] using c.pow_len_eq_zero
              simp [hk1, h1]
            · have hne : c.len - 1 ≠ 0 := by omega
              have h1 : (lefschetzOp K r ^ (c.len - 1)) (lefschetzOp K r c.gen) = 0 := by
                rw [← mul_apply_eq_comp, ← pow_succ, show c.len - 1 + 1 = c.len by omega]
                exact c.pow_len_eq_zero
              have h2 : (lefschetzOp K r ^ (c.len - 1 - 1)) (lefschetzOp K r c.gen) =
                  (lefschetzOp K r ^ (c.len - 1)) c.gen := by
                rw [← mul_apply_eq_comp, ← pow_succ,
                  show c.len - 1 - 1 + 1 = c.len - 1 by omega]
              simp only [hne, ↓reduceIte, map_neg, map_smul, h1, h2, neg_add_cancel]
              rfl }
      else
        { startDeg := c.startDeg
          len := c.len + 1
          gen := (splitEquiv K r).symm (c.gen, 0)
          gen_mem := splitEquiv_symm_mem_degSubmodule c.gen_mem (fun _ _ ↦ rfl)
          pow_len_eq_zero := by
            apply (splitEquiv K r).injective
            rw [splitEquiv_lefschetzOp_pow, LinearEquiv.apply_symm_apply, prodOp_pow_apply,
              map_zero, map_zero]
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, c.pow_len_eq_zero,
              smul_zero, add_zero]
            rw [pow_succ', mul_apply_eq_comp, c.pow_len_eq_zero, map_zero]
            rfl }

private theorem stepPairChains_valid {K : Type u} [Field K] {cap : Option ℕ}
    (hcap : match cap with | none => CharZero K | some p => p.Prime ∧ CharP K p)
    {r : ℕ} (c : GradedChain K r) (hv : ValidChain cap r c.startDeg c.len) (b : Bool) :
    ValidChain cap (r + 1) (stepPairChains hcap c b).startDeg (stepPairChains hcap c b).len := by
  classical
  by_cases hz : c.len = 0
  · simp only [stepPairChains, hz, ↓reduceDIte]
    cases cap <;> simp [ValidChain]
  · by_cases hfull : cap = some c.len
    · cases cap with
      | none => cases hfull
      | some p =>
        injection hfull with hpeq
        cases b <;> simp [stepPairChains, hz, hpeq, ValidChain]
    · cases b
      · simp only [stepPairChains, hz, hfull, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        cases cap with
        | none =>
          rcases hv with h0 | hdeg
          · exact absurd h0 hz
          · right; omega
        | some p =>
          rcases hv with h0 | hp | ⟨hlt, hdeg⟩
          · exact absurd h0 hz
          · exact absurd (congrArg some hp.symm) hfull
          · by_cases hkp : c.len + 1 = p
            · right; left; exact hkp
            · right; right; omega
      · simp only [stepPairChains, hz, hfull, ↓reduceDIte, ↓reduceIte]
        cases cap with
        | none =>
          rcases hv with h0 | hdeg
          · exact absurd h0 hz
          · by_cases hk1 : c.len = 1
            · left; omega
            · right; omega
        | some p =>
          rcases hv with h0 | hp | ⟨hlt, hdeg⟩
          · exact absurd h0 hz
          · exact absurd (congrArg some hp.symm) hfull
          · by_cases hk1 : c.len = 1
            · left; omega
            · right; right; omega

private noncomputable def stepPairCoordEquiv {K : Type u} [Field K] {cap : Option ℕ}
    (hcap : match cap with | none => CharZero K | some p => p.Prime ∧ CharP K p)
    {r : ℕ} (c : GradedChain K r) (hv : ValidChain cap r c.startDeg c.len) :
    ((b : Bool) → Fin (stepPairChains hcap c b).len → K) ≃
      (Fin c.len → K) × (Fin c.len → K) := by
  classical
  by_cases hz : c.len = 0
  · refine
      { toFun := fun _ ↦ (fun j ↦ absurd j.isLt (by omega), fun j ↦ absurd j.isLt (by omega))
        invFun := fun _ b j ↦ by
          have : (stepPairChains hcap c b).len = 0 := by simp [stepPairChains, hz]
          exact absurd j.isLt (by omega)
        left_inv := fun α ↦ by
          funext b j
          have : (stepPairChains hcap c b).len = 0 := by simp [stepPairChains, hz]
          exact absurd j.isLt (by omega)
        right_inv := fun p ↦ by
          ext j <;> exact absurd j.isLt (by omega) }
  · by_cases hfull : cap = some c.len
    · have hlenF : (stepPairChains hcap c false).len = c.len := by
        simp [stepPairChains, hz, hfull]
      have hlenT : (stepPairChains hcap c true).len = c.len := by
        simp [stepPairChains, hz, hfull]
      refine
        { toFun := fun α ↦
            (fun j ↦ α false (j.cast hlenF.symm),
             fun j ↦ α true (j.cast hlenT.symm) +
               if h : j.val + 1 < c.len then
                 ((j.val + 1 : ℕ) : K) * α false ⟨j.val + 1, hlenF.symm ▸ h⟩
               else 0)
          invFun := fun p b j ↦
            match b with
            | false => p.1 (j.cast hlenF)
            | true =>
              p.2 (j.cast hlenT) -
                if h : j.val + 1 < c.len then
                  ((j.val + 1 : ℕ) : K) * p.1 ⟨j.val + 1, h⟩
                else 0
          left_inv := fun α ↦ by
            funext b j
            cases b
            · simp
            · dsimp
              split_ifs with h <;> simp
          right_inv := fun p ↦ by
            ext j
            · simp
            · dsimp
              split_ifs with h <;> simp }
    · have hkpos : 0 < c.len := Nat.pos_of_ne_zero hz
      have hkp : ∀ p, cap = some p → c.len < p := by
        intro p hp
        subst hp
        rcases hv with h0 | hpeq | ⟨hlt, _⟩
        · exact absurd h0 hz
        · exact absurd (congrArg some hpeq.symm) hfull
        · exact hlt
      have hkne : (c.len : K) ≠ 0 := nat_cast_ne_zero_of_cap hcap hkpos hkp
      have hlenF : (stepPairChains hcap c false).len = c.len + 1 := by
        simp [stepPairChains, hz, hfull]
      have hlenT : (stepPairChains hcap c true).len = c.len - 1 := by
        simp [stepPairChains, hz, hfull]
      refine
        { toFun := fun α ↦
            (fun j ↦
              α false ⟨j.val, by omega⟩ +
                if h : 0 < j.val then α true ⟨j.val - 1, by omega⟩ else 0,
             fun j ↦
              ((j.val + 1 : ℕ) : K) * α false ⟨j.val + 1, by omega⟩ +
                if h : j.val < c.len - 1 then
                  ((j.val : K) - ((c.len - 1 : ℕ) : K)) * α true ⟨j.val, by omega⟩
                else 0)
          invFun := fun p b j ↦
            match b with
            | false =>
              if h0 : j.val = 0 then p.1 ⟨0, hkpos⟩
              else if hlast : j.val = c.len then (c.len : K)⁻¹ * p.2 ⟨c.len - 1, by omega⟩
              else
                p.1 ⟨j.val, by omega⟩ -
                  (c.len : K)⁻¹ *
                    ((j.val : K) * p.1 ⟨j.val, by omega⟩ - p.2 ⟨j.val - 1, by omega⟩)
            | true =>
              (c.len : K)⁻¹ *
                (((j.val + 1 : ℕ) : K) * p.1 ⟨j.val + 1, by omega⟩ - p.2 ⟨j.val, by omega⟩)
          left_inv := fun α ↦ by
            funext b j
            cases b
            · have hj : j.val < c.len + 1 := hlenF ▸ j.isLt
              dsimp only
              by_cases h0 : j.val = 0
              · rw [dite_eq_left h0]
                have hj0 : (⟨0, by omega⟩ : Fin (stepPairChains hcap c false).len) = j :=
                  Fin.ext h0.symm
                simp [hj0]
              · rw [dite_eq_right h0]
                by_cases hlast : j.val = c.len
                · rw [dite_eq_left hlast]
                  have hne : ¬ (c.len - 1 < c.len - 1) := lt_irrefl _
                  have hidx1 : (⟨c.len - 1 + 1, by omega⟩ :
                      Fin (stepPairChains hcap c false).len) = j :=
                    Fin.ext (show c.len - 1 + 1 = j.val by omega)
                  have hcast : (((c.len - 1 + 1 : ℕ) : K)) = (c.len : K) := by
                    congr 1; omega
                  rw [dite_eq_right hne, add_zero, hidx1, hcast, inv_mul_cancel_left₀ hkne]
                · rw [dite_eq_right hlast]
                  have hjpos : 0 < j.val := by omega
                  have hjlt : j.val - 1 < c.len - 1 := by omega
                  have hidx0 : (⟨j.val, by omega⟩ : Fin (stepPairChains hcap c false).len) = j :=
                    Fin.ext rfl
                  have hidx1 : (⟨j.val - 1 + 1, by omega⟩ :
                      Fin (stepPairChains hcap c false).len) = j :=
                    Fin.ext (show j.val - 1 + 1 = j.val by omega)
                  have hcast1 : (((j.val - 1 + 1 : ℕ) : K)) = (j.val : K) := by congr 1; omega
                  have hcast2 : ((j.val - 1 : ℕ) : K) - ((c.len - 1 : ℕ) : K) =
                      (j.val : K) - (c.len : K) := by
                    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
                    push_cast
                    ring
                  rw [dite_eq_left hjpos, dite_eq_left hjlt, hidx0, hidx1, hcast1, hcast2]
                  field_simp [hkne]
                  ring
            · have hj : j.val < c.len - 1 := hlenT ▸ j.isLt
              dsimp only
              have hjpos : 0 < j.val + 1 := by omega
              have hidxT : (⟨j.val + 1 - 1, by omega⟩ :
                  Fin (stepPairChains hcap c true).len) = j :=
                Fin.ext (show j.val + 1 - 1 = j.val by omega)
              have hidxT2 : (⟨j.val, by omega⟩ :
                  Fin (stepPairChains hcap c true).len) = j := Fin.ext rfl
              have hcast : ((j.val : K) - ((c.len - 1 : ℕ) : K)) =
                  ((j.val + 1 : ℕ) : K) - (c.len : K) := by
                rw [Nat.cast_sub (by omega)]
                push_cast
                ring
              rw [dite_eq_left hjpos, dite_eq_left hj, hidxT, hidxT2, hcast]
              field_simp [hkne]
              ring
          right_inv := fun p ↦ by
            ext j
            · dsimp only
              by_cases h0 : j.val = 0
              · rw [dite_eq_left h0, dite_eq_right (by omega : ¬ (0 < j.val)), add_zero]
                have hj : (⟨0, hkpos⟩ : Fin c.len) = j := Fin.ext h0.symm
                rw [hj]
              · have hne : j.val ≠ c.len := by omega
                have hpos : 0 < j.val := by omega
                have hidx : (⟨j.val - 1 + 1, by omega⟩ : Fin c.len) = j :=
                  Fin.ext (show j.val - 1 + 1 = j.val by omega)
                have hidx0 : (⟨j.val, by omega⟩ : Fin c.len) = j := Fin.ext rfl
                have hcast : (((j.val - 1 + 1 : ℕ) : K)) = (j.val : K) := by congr 1; omega
                rw [dite_eq_right h0, dite_eq_right hne, dite_eq_left hpos, hidx, hidx0, hcast]
                ring
            · dsimp only
              have hne0 : j.val + 1 ≠ 0 := by omega
              rw [dite_eq_right hne0]
              by_cases hlt : j.val < c.len - 1
              · have hnelast : j.val + 1 ≠ c.len := by omega
                have hcast : ((j.val : K) - ((c.len - 1 : ℕ) : K)) =
                    ((j.val + 1 : ℕ) : K) - (c.len : K) := by
                  rw [Nat.cast_sub (by omega)]
                  push_cast
                  ring
                have hidx : (⟨j.val + 1 - 1, by omega⟩ : Fin c.len) = j :=
                  Fin.ext (show j.val + 1 - 1 = j.val by omega)
                have hidx0 : (⟨j.val, by omega⟩ : Fin c.len) = j := Fin.ext rfl
                rw [dite_eq_right hnelast, dite_eq_left hlt, hcast, hidx, hidx0]
                field_simp [hkne]
                ring
              · have hjlast : j.val + 1 = c.len := by omega
                have hidx : (⟨c.len - 1, by omega⟩ : Fin c.len) = j :=
                  Fin.ext (show c.len - 1 = j.val by omega)
                have hcast : (((j.val + 1 : ℕ) : K)) = (c.len : K) := by congr 1
                rw [dite_eq_left hjlast, dite_eq_right hlt, add_zero, hidx, hcast,
                  mul_inv_cancel_left₀ hkne] }

private theorem splitEquiv_evalPairChains {K : Type u} [Field K] {cap : Option ℕ}
    (hcap : match cap with | none => CharZero K | some p => p.Prime ∧ CharP K p)
    {r : ℕ} (c : GradedChain K r) (hv : ValidChain cap r c.startDeg c.len)
    (α : (b : Bool) → Fin (stepPairChains hcap c b).len → K) :
    splitEquiv K r (evalChains (stepPairChains hcap c) α) =
      (∑ j : Fin c.len,
          (stepPairCoordEquiv hcap c hv α).1 j • (lefschetzOp K r ^ (j : ℕ)) c.gen,
       ∑ j : Fin c.len,
          (stepPairCoordEquiv hcap c hv α).2 j • (lefschetzOp K r ^ (j : ℕ)) c.gen) := by
  classical
  have hsum : splitEquiv K r (evalChains (stepPairChains hcap c) α) =
      ∑ b : Bool, ∑ j : Fin (stepPairChains hcap c b).len,
        α b j • (prodOp K r ^ (j : ℕ)) (splitEquiv K r (stepPairChains hcap c b).gen) := by
    simp only [evalChains, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
      splitEquiv_lefschetzOp_pow]
  rw [hsum, Fintype.sum_bool]
  by_cases hz : c.len = 0
  · have hF : (stepPairChains hcap c false).len = 0 := by simp [stepPairChains, hz]
    have hT : (stepPairChains hcap c true).len = 0 := by simp [stepPairChains, hz]
    have : IsEmpty (Fin c.len) := ⟨fun j ↦ by have := j.isLt; omega⟩
    have : IsEmpty (Fin (stepPairChains hcap c false).len) := ⟨fun j ↦ by have := j.isLt; omega⟩
    have : IsEmpty (Fin (stepPairChains hcap c true).len) := ⟨fun j ↦ by have := j.isLt; omega⟩
    ext I <;> simp
  · obtain ⟨k, hclen⟩ := Nat.exists_eq_succ_of_ne_zero hz
    have hpow_zero : (lefschetzOp K r ^ (k + 1)) c.gen = 0 := by
      simpa [hclen] using c.pow_len_eq_zero
    by_cases hfull : cap = some c.len
    · have hlenF : (stepPairChains hcap c false).len = c.len := by
        simp [stepPairChains, hz, hfull]
      have hlenT : (stepPairChains hcap c true).len = c.len := by
        simp [stepPairChains, hz, hfull]
      have hgenF : splitEquiv K r (stepPairChains hcap c false).gen = (c.gen, 0) := by
        simp [stepPairChains, hz, hfull]
      have hgenT : splitEquiv K r (stepPairChains hcap c true).gen = (0, c.gen) := by
        simp [stepPairChains, hz, hfull]
      rw [hgenF, hgenT]
      simp_rw [prodOp_pow_apply, map_zero, zero_add]
      ext I
      · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
        refine Finset.sum_equiv (finCongr hlenF) (by simp) fun j _ ↦ ?_
        simp [stepPairCoordEquiv, hz, hfull]
      · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, smul_zero, ite_self, add_zero]
        have hTsum :
            ∑ x : Fin (stepPairChains hcap c true).len,
                α true x * (lefschetzOp K r ^ (x : ℕ)) c.gen I =
              ∑ j : Fin c.len,
                α true (j.cast hlenT.symm) * (lefschetzOp K r ^ (j : ℕ)) c.gen I :=
          Finset.sum_equiv (finCongr hlenT) (by simp) fun j _ ↦ by simp
        have hFsum :
            ∑ x : Fin (stepPairChains hcap c false).len,
                α false x *
                  (if (x : ℕ) = 0 then (0 : BooleanAlg K r)
                   else ((x : ℕ) : K) • (lefschetzOp K r ^ ((x : ℕ) - 1)) c.gen) I =
              ∑ j : Fin c.len,
                (if h : j.val + 1 < c.len then
                  ((j.val + 1 : ℕ) : K) * α false ⟨j.val + 1, hlenF.symm ▸ h⟩
                else 0) * (lefschetzOp K r ^ (j : ℕ)) c.gen I := by
          have h1 :
              ∑ x : Fin (stepPairChains hcap c false).len,
                  α false x *
                    (if (x : ℕ) = 0 then (0 : BooleanAlg K r)
                     else ((x : ℕ) : K) • (lefschetzOp K r ^ ((x : ℕ) - 1)) c.gen) I =
                ∑ j : Fin (k + 1),
                  if (j : ℕ) = 0 then 0
                  else α false (j.cast (hlenF.trans hclen).symm) *
                    (((j : ℕ) : K) * (lefschetzOp K r ^ ((j : ℕ) - 1)) c.gen I) := by
            refine Finset.sum_equiv (finCongr (hlenF.trans hclen)) (by simp) fun j _ ↦ ?_
            by_cases hj0 : (j : ℕ) = 0
            · simp [hj0]
            · simp [hj0]
          have h2 :
              ∑ j : Fin c.len,
                  (if h : j.val + 1 < c.len then
                    ((j.val + 1 : ℕ) : K) * α false ⟨j.val + 1, hlenF.symm ▸ h⟩
                  else 0) * (lefschetzOp K r ^ (j : ℕ)) c.gen I =
                ∑ j : Fin (k + 1),
                  (if h : j.val + 1 < k + 1 then
                    ((j.val + 1 : ℕ) : K) * α false ⟨j.val + 1, by omega⟩
                  else 0) * (lefschetzOp K r ^ (j : ℕ)) c.gen I := by
            refine Finset.sum_equiv (finCongr hclen) (by simp) fun j _ ↦ ?_
            by_cases hlt : j.val + 1 < c.len
            · have hlt' : j.val + 1 < k + 1 := by omega
              simp only [hlt, hlt', ↓reduceDIte, finCongr_apply, Fin.val_cast]
            · have hlt' : ¬ (j.val + 1 < k + 1) := by omega
              simp only [hlt, hlt', ↓reduceDIte, finCongr_apply, Fin.val_cast]
          rw [h1, h2, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
          simp only [Fin.val_zero, ↓reduceIte, zero_add, Fin.val_succ, Nat.succ_ne_zero,
            Nat.add_sub_cancel, Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
            zero_mul, add_zero]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hjlt : j.val + 1 < k + 1 := by omega
          simp only [hjlt, ↓reduceDIte]
          have hidx : (j.succ.cast (hlenF.trans hclen).symm :
              Fin (stepPairChains hcap c false).len) = ⟨j.val + 1, by omega⟩ := Fin.ext rfl
          rw [hidx]; ring
        rw [hTsum, hFsum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [stepPairCoordEquiv, hz, hfull, ↓reduceDIte, Equiv.coe_fn_mk]
        ring
    · have hlenF : (stepPairChains hcap c false).len = k + 2 := by
        simp only [stepPairChains, hz, hfull, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
        omega
      have hlenT : (stepPairChains hcap c true).len = k := by
        simp only [stepPairChains, hz, hfull, ↓reduceDIte, ↓reduceIte]
        omega
      have hgenF : splitEquiv K r (stepPairChains hcap c false).gen = (c.gen, 0) := by
        simp [stepPairChains, hz, hfull]
      have hgenT : splitEquiv K r (stepPairChains hcap c true).gen =
          (lefschetzOp K r c.gen, -((k : K) • c.gen)) := by
        have hk : c.len - 1 = k := by omega
        simp [stepPairChains, hz, hfull, hk]
      rw [hgenF, hgenT]
      simp_rw [prodOp_pow_apply, map_zero, zero_add]
      have hpow_step : ∀ n : ℕ, (lefschetzOp K r ^ n) (lefschetzOp K r c.gen) =
          (lefschetzOp K r ^ (n + 1)) c.gen := fun n ↦ by
        rw [← mul_apply_eq_comp, ← pow_succ]
      ext I
      · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, hpow_step]
        have hFsum :
            ∑ x : Fin (stepPairChains hcap c false).len,
                α false x * (lefschetzOp K r ^ (x : ℕ)) c.gen I =
              ∑ j : Fin (k + 1),
                α false ⟨j.val, by omega⟩ * (lefschetzOp K r ^ (j : ℕ)) c.gen I := by
          have h1 :
              ∑ x : Fin (stepPairChains hcap c false).len,
                  α false x * (lefschetzOp K r ^ (x : ℕ)) c.gen I =
                ∑ j : Fin (k + 2),
                  α false (j.cast hlenF.symm) * (lefschetzOp K r ^ (j : ℕ)) c.gen I :=
            Finset.sum_equiv (finCongr hlenF) (by simp) fun j _ ↦ by simp
          rw [h1, Fin.sum_univ_castSucc]
          simp only [Fin.val_last, hpow_zero, Pi.zero_apply, mul_zero, add_zero]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 2
        have hTsum :
            ∑ x : Fin (stepPairChains hcap c true).len,
                α true x * (lefschetzOp K r ^ ((x : ℕ) + 1)) c.gen I =
              ∑ j : Fin (k + 1),
                (if h : 0 < j.val then α true ⟨j.val - 1, by omega⟩ else 0) *
                  (lefschetzOp K r ^ (j : ℕ)) c.gen I := by
          have h1 :
              ∑ x : Fin (stepPairChains hcap c true).len,
                  α true x * (lefschetzOp K r ^ ((x : ℕ) + 1)) c.gen I =
                ∑ j : Fin k,
                  α true (j.cast hlenT.symm) * (lefschetzOp K r ^ ((j : ℕ) + 1)) c.gen I :=
            Finset.sum_equiv (finCongr hlenT) (by simp) fun j _ ↦ by simp
          rw [h1, Fin.sum_univ_succ]
          simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add,
            Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 2
        have hRhs :
            ∑ j : Fin c.len,
                (stepPairCoordEquiv hcap c hv α).1 j * (lefschetzOp K r ^ (j : ℕ)) c.gen I =
              ∑ j : Fin (k + 1),
                (α false ⟨j.val, by omega⟩ +
                  if h : 0 < j.val then α true ⟨j.val - 1, by omega⟩ else 0) *
                  (lefschetzOp K r ^ (j : ℕ)) c.gen I := by
          refine Finset.sum_equiv (finCongr hclen) (by simp) fun j _ ↦ ?_
          simp only [stepPairCoordEquiv, hz, hfull, ↓reduceDIte, Equiv.coe_fn_mk,
            finCongr_apply, Fin.val_cast]
        rw [hTsum, hFsum, hRhs, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, map_neg, map_smul, Pi.neg_apply]
        have hFsum :
            ∑ x : Fin (stepPairChains hcap c false).len,
                α false x *
                  (if (x : ℕ) = 0 then (0 : BooleanAlg K r)
                   else ((x : ℕ) : K) • (lefschetzOp K r ^ ((x : ℕ) - 1)) c.gen) I =
              ∑ j : Fin (k + 1),
                (((j.val + 1 : ℕ) : K) * α false ⟨j.val + 1, by omega⟩) *
                  (lefschetzOp K r ^ (j : ℕ)) c.gen I := by
          have h1 :
              ∑ x : Fin (stepPairChains hcap c false).len,
                  α false x *
                    (if (x : ℕ) = 0 then (0 : BooleanAlg K r)
                     else ((x : ℕ) : K) • (lefschetzOp K r ^ ((x : ℕ) - 1)) c.gen) I =
                ∑ j : Fin (k + 2),
                  if (j : ℕ) = 0 then 0
                  else α false (j.cast hlenF.symm) *
                    (((j : ℕ) : K) * (lefschetzOp K r ^ ((j : ℕ) - 1)) c.gen I) := by
            refine Finset.sum_equiv (finCongr hlenF) (by simp) fun j _ ↦ ?_
            by_cases hj0 : (j : ℕ) = 0
            · simp [hj0]
            · simp [hj0]
          rw [h1, Fin.sum_univ_succ]
          simp only [Fin.val_zero, ↓reduceIte, zero_add, Fin.val_succ, Nat.succ_ne_zero,
            Nat.add_sub_cancel]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hidx : (j.succ.cast hlenF.symm : Fin (stepPairChains hcap c false).len) =
              ⟨j.val + 1, by omega⟩ := Fin.ext rfl
          rw [hidx]; ring
        have hTsum :
            ∑ x : Fin (stepPairChains hcap c true).len,
                α true x *
                  (-((k : K) * (lefschetzOp K r ^ (x : ℕ)) c.gen I) +
                    (if (x : ℕ) = 0 then (0 : BooleanAlg K r)
                     else ((x : ℕ) : K) •
                       (lefschetzOp K r ^ ((x : ℕ) - 1)) (lefschetzOp K r c.gen)) I) =
              ∑ j : Fin (k + 1),
                (if h : j.val < k then
                  ((j.val : K) - (k : K)) * α true ⟨j.val, by omega⟩
                else 0) * (lefschetzOp K r ^ (j : ℕ)) c.gen I := by
          have h1 :
              ∑ x : Fin (stepPairChains hcap c true).len,
                  α true x *
                    (-((k : K) * (lefschetzOp K r ^ (x : ℕ)) c.gen I) +
                      (if (x : ℕ) = 0 then (0 : BooleanAlg K r)
                       else ((x : ℕ) : K) •
                         (lefschetzOp K r ^ ((x : ℕ) - 1)) (lefschetzOp K r c.gen)) I) =
                ∑ j : Fin k,
                  (((j : ℕ) : K) - (k : K)) * α true (j.cast hlenT.symm) *
                    (lefschetzOp K r ^ (j : ℕ)) c.gen I := by
            refine Finset.sum_equiv (finCongr hlenT) (by simp) fun j _ ↦ ?_
            have hcastj : (finCongr hlenT j).cast hlenT.symm = j := Fin.ext rfl
            rw [hcastj]
            simp only [finCongr_apply, Fin.val_cast]
            by_cases hj0 : (j : ℕ) = 0
            · simp only [hj0, ↓reduceIte, Pi.zero_apply, add_zero, Nat.cast_zero, zero_sub]
              ring
            · simp only [hj0, ↓reduceIte, Pi.smul_apply, smul_eq_mul, hpow_step,
                show (j : ℕ) - 1 + 1 = (j : ℕ) by omega]
              ring
          rw [h1, Fin.sum_univ_castSucc]
          simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero,
            Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 2
        have hRhs :
            ∑ j : Fin c.len,
                (stepPairCoordEquiv hcap c hv α).2 j * (lefschetzOp K r ^ (j : ℕ)) c.gen I =
              ∑ j : Fin (k + 1),
                (((j.val + 1 : ℕ) : K) * α false ⟨j.val + 1, by omega⟩ +
                  if h : j.val < k then
                    ((j.val : K) - (k : K)) * α true ⟨j.val, by omega⟩
                  else 0) * (lefschetzOp K r ^ (j : ℕ)) c.gen I := by
          refine Finset.sum_equiv (finCongr hclen) (by simp) fun j _ ↦ ?_
          simp only [stepPairCoordEquiv, hz, hfull, ↓reduceDIte, Equiv.coe_fn_mk,
            finCongr_apply, Fin.val_cast]
          by_cases hlt : j.val < c.len - 1
          · have hlt' : j.val < k := by omega
            have hksub : c.len - 1 = k := by omega
            simp only [hlt', ↓reduceDIte, hksub]
          · have hlt' : ¬ (j.val < k) := by omega
            simp only [hlt, hlt', ↓reduceDIte]
        rw [hTsum, hFsum, hRhs, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring

private theorem exists_chainDecomp {K : Type u} [Field K] {cap : Option ℕ}
    (hcap : match cap with | none => CharZero K | some p => p.Prime ∧ CharP K p) :
    ∀ r : ℕ, Nonempty (ChainDecomp K cap r)
  | 0 => by
    refine ⟨{
      idx := Unit
      fintypeIdx := inferInstance
      chain := fun _ ↦
        { startDeg := 0
          len := 1
          gen := fun _ ↦ 1
          gen_mem := fun I hI ↦ absurd (Finset.eq_empty_of_isEmpty I ▸ Finset.card_empty) hI
          pow_len_eq_zero := by
            ext I
            simp [Finset.eq_empty_of_isEmpty I] }
      valid := fun _ ↦ by
        cases cap with
        | none => right; rfl
        | some p => right; right; exact ⟨hcap.1.one_lt, rfl⟩
      bijective := by
        constructor
        · intro α β h
          funext u j
          have hval := congrFun h ∅
          simp only [evalChains, LinearMap.coe_mk, AddHom.coe_mk,
            Pi.smul_apply, smul_eq_mul, Fintype.sum_unique] at hval
          have hu : u = () := rfl
          have hj : j = 0 := Subsingleton.elim _ _
          subst hu; subst hj
          simpa using hval
        · intro f
          refine ⟨fun _ _ ↦ f ∅, ?_⟩
          ext I
          have hI : I = ∅ := Finset.eq_empty_of_isEmpty I
          subst hI
          simp [evalChains] }⟩
  | r + 1 => by
    obtain ⟨D⟩ := exists_chainDecomp hcap r
    let := D.fintypeIdx
    refine ⟨{
      idx := D.idx × Bool
      fintypeIdx := inferInstance
      chain := fun p ↦ stepPairChains hcap (D.chain p.1) p.2
      valid := fun p ↦ stepPairChains_valid hcap (D.chain p.1) (D.valid p.1) p.2
      bijective := by
        have hcomp :
            ∀ α : (p : D.idx × Bool) → Fin (stepPairChains hcap (D.chain p.1) p.2).len → K,
              splitEquiv K r
                (@evalChains K _ (r + 1) (D.idx × Bool) inferInstance
                  (fun p ↦ stepPairChains hcap (D.chain p.1) p.2) α) =
              (evalChains D.chain (fun i ↦
                  (stepPairCoordEquiv hcap (D.chain i) (D.valid i) (fun b ↦ α (i, b))).1),
               evalChains D.chain (fun i ↦
                  (stepPairCoordEquiv hcap (D.chain i) (D.valid i) (fun b ↦ α (i, b))).2)) := by
          intro α
          have hsplit :
              @evalChains K _ (r + 1) (D.idx × Bool) inferInstance
                  (fun p ↦ stepPairChains hcap (D.chain p.1) p.2) α =
                ∑ i : D.idx, evalChains (stepPairChains hcap (D.chain i)) (fun b ↦ α (i, b)) := by
            simp only [evalChains, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type]
          rw [hsplit, map_sum]
          have hstep :
              ∑ i : D.idx, splitEquiv K r
                  (evalChains (stepPairChains hcap (D.chain i)) (fun b ↦ α (i, b))) =
                ∑ i : D.idx,
                  (∑ j : Fin (D.chain i).len,
                      (stepPairCoordEquiv hcap (D.chain i) (D.valid i) (fun b ↦ α (i, b))).1 j •
                        (lefschetzOp K r ^ (j : ℕ)) (D.chain i).gen,
                   ∑ j : Fin (D.chain i).len,
                      (stepPairCoordEquiv hcap (D.chain i) (D.valid i) (fun b ↦ α (i, b))).2 j •
                        (lefschetzOp K r ^ (j : ℕ)) (D.chain i).gen) :=
            Finset.sum_congr rfl fun i _ ↦
              splitEquiv_evalPairChains hcap (D.chain i) (D.valid i) (fun b ↦ α (i, b))
          rw [hstep]
          ext I <;> simp [evalChains, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
        let eCurry : ((p : D.idx × Bool) → Fin (stepPairChains hcap (D.chain p.1) p.2).len → K) ≃
            ((i : D.idx) → (b : Bool) → Fin (stepPairChains hcap (D.chain i) b).len → K) :=
          { toFun := fun α i b ↦ α (i, b)
            invFun := fun α p ↦ α p.1 p.2
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        let eCoord :
            ((i : D.idx) → (b : Bool) → Fin (stepPairChains hcap (D.chain i) b).len → K) ≃
              ((i : D.idx) → (Fin (D.chain i).len → K) × (Fin (D.chain i).len → K)) :=
          Equiv.piCongrRight fun i ↦ stepPairCoordEquiv hcap (D.chain i) (D.valid i)
        let eProd :
            ((i : D.idx) → (Fin (D.chain i).len → K) × (Fin (D.chain i).len → K)) ≃
              ((i : D.idx) → Fin (D.chain i).len → K) × ((i : D.idx) → Fin (D.chain i).len → K) :=
          Equiv.arrowProdEquivProdArrow _ _ _
        have hbij_prod :
            Function.Bijective
              (Prod.map (evalChains D.chain) (evalChains D.chain)) :=
          D.bijective.prodMap D.bijective
        have hbij_comp :
            Function.Bijective
              ((splitEquiv K r).toFun ∘
                @evalChains K _ (r + 1) (D.idx × Bool) inferInstance
                  (fun p ↦ stepPairChains hcap (D.chain p.1) p.2)) := by
          have heq :
              (splitEquiv K r).toFun ∘
                @evalChains K _ (r + 1) (D.idx × Bool) inferInstance
                  (fun p ↦ stepPairChains hcap (D.chain p.1) p.2) =
                Prod.map (evalChains D.chain) (evalChains D.chain) ∘
                  (eCurry.trans (eCoord.trans eProd)) := by
            funext α
            exact hcomp α
          rw [heq]
          exact hbij_prod.comp (eCurry.trans (eCoord.trans eProd)).bijective
        exact (Function.Bijective.of_comp_iff' (splitEquiv K r).bijective _).mp hbij_comp }⟩

private theorem chainDecomp_coord_support {K : Type u} [CommRing K] {cap : Option ℕ} {r d : ℕ}
    (D : ChainDecomp K cap r)
    (α : (i : D.idx) → Fin (D.chain i).len → K)
    (hdeg : @evalChains K _ r D.idx D.fintypeIdx D.chain α ∈ degSubmodule K r d)
    (hker : lefschetzOp K r (@evalChains K _ r D.idx D.fintypeIdx D.chain α) = 0) :
    ∀ i (j : Fin (D.chain i).len), α i j ≠ 0 →
      (D.chain i).startDeg + (j : ℕ) = d ∧ (j : ℕ) + 1 = (D.chain i).len := by
  classical
  let := D.fintypeIdx
  have hdeg_coord : ∀ i (j : Fin (D.chain i).len),
      (D.chain i).startDeg + (j : ℕ) ≠ d → α i j = 0 := by
    let α' : (i : D.idx) → Fin (D.chain i).len → K :=
      fun i j ↦ if (D.chain i).startDeg + (j : ℕ) = d then α i j else 0
    have heq : evalChains D.chain α' = evalChains D.chain α := by
      ext I
      by_cases hI : I.card = d
      · simp only [evalChains, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, α']
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with h
        · rfl
        · have hmem := lefschetzOp_pow_mem_degSubmodule (j : ℕ) (D.chain i).gen_mem
          rw [hmem I (by omega), zero_mul, mul_zero]
      · rw [hdeg I hI]
        simp only [evalChains, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, α']
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with h
        · have hmem := lefschetzOp_pow_mem_degSubmodule (j : ℕ) (D.chain i).gen_mem
          rw [hmem I (by omega), mul_zero]
        · rw [zero_mul]
    have hα : α' = α := D.bijective.1 heq
    intro i j hne
    have hval := congrFun (congrFun hα i) j
    simpa [α', hne] using hval.symm
  have hker_coord : ∀ i (j : Fin (D.chain i).len),
      (j : ℕ) + 1 < (D.chain i).len → α i j = 0 := by
    let β : (i : D.idx) → Fin (D.chain i).len → K :=
      fun i j ↦ if h : 0 < (j : ℕ) then α i ⟨(j : ℕ) - 1, by omega⟩ else 0
    have hL : lefschetzOp K r (evalChains D.chain α) = evalChains D.chain β := by
      simp only [evalChains, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h0 : (D.chain i).len = 0
      · have : IsEmpty (Fin (D.chain i).len) := ⟨fun j ↦ by have := j.isLt; omega⟩
        simp
      · obtain ⟨k, hlen⟩ := Nat.exists_eq_succ_of_ne_zero h0
        have hpow_i : (lefschetzOp K r ^ (k + 1)) (D.chain i).gen = 0 := by
          simpa [hlen] using (D.chain i).pow_len_eq_zero
        have h1 :
            ∑ j : Fin (D.chain i).len,
                α i j • lefschetzOp K r ((lefschetzOp K r ^ (j : ℕ)) (D.chain i).gen) =
              ∑ j : Fin (k + 1),
                α i (j.cast hlen.symm) •
                  (lefschetzOp K r ^ ((j : ℕ) + 1)) (D.chain i).gen := by
          refine Finset.sum_equiv (finCongr hlen) (by simp) fun j _ ↦ ?_
          rw [← mul_apply_eq_comp, ← pow_succ']
          rfl
        have h2 :
            ∑ j : Fin (D.chain i).len,
                β i j • (lefschetzOp K r ^ (j : ℕ)) (D.chain i).gen =
              ∑ j : Fin (k + 1),
                β i (j.cast hlen.symm) • (lefschetzOp K r ^ (j : ℕ)) (D.chain i).gen :=
          Finset.sum_equiv (finCongr hlen) (by simp) fun j _ ↦ by simp
        rw [h1, h2, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
        simp only [Fin.val_last, hpow_i, smul_zero, add_zero, Fin.val_cast,
          Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_smul, zero_add, β, Fin.val_succ,
          Nat.succ_pos, Nat.add_sub_cancel, Fin.val_castSucc]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 2
    have hβ : β = 0 := D.bijective.1 (by rw [← hL, hker, map_zero])
    intro i j hlt
    have hval := congrFun (congrFun hβ i) ⟨(j : ℕ) + 1, hlt⟩
    simpa [β] using hval
  intro i j hne
  constructor
  · by_contra h
    exact hne (hdeg_coord i j h)
  · by_contra h
    exact hne (hker_coord i j (by omega))

/-- Characteristic-`0` Hard Lefschetz injectivity on `BooleanAlg K r`: for `2 * d < r`, the
Lefschetz operator `lefschetzOp K r` is injective on `degSubmodule K r d`. -/
theorem lefschetzOp_injective_of_charZero {K : Type u} [Field K] [CharZero K] {r d : ℕ}
    (hd : 2 * d < r) :
    Set.InjOn (lefschetzOp K r) (degSubmodule K r d) := by
  intro f₁ hf₁ f₂ hf₂ hEq
  have hmem : f₁ - f₂ ∈ degSubmodule K r d := Submodule.sub_mem _ hf₁ hf₂
  have hker : lefschetzOp K r (f₁ - f₂) = 0 := by rw [map_sub, hEq, sub_self]
  obtain ⟨D⟩ := exists_chainDecomp (K := K) (cap := none) inferInstance r
  obtain ⟨α, hα⟩ := D.bijective.2 (f₁ - f₂)
  have hα0 : α = 0 := by
    funext i j
    by_contra hne
    have ⟨hdeg, htop⟩ := chainDecomp_coord_support D α (hα.symm ▸ hmem) (hα.symm ▸ hker) i j hne
    rcases D.valid i with h0 | hbal
    · omega
    · omega
  have hsub : f₁ - f₂ = 0 := by rw [← hα, hα0, map_zero]
  exact sub_eq_zero.mp hsub

/-- Modular Hard Lefschetz injectivity below the characteristic threshold on `BooleanAlg K r`: in
prime characteristic `p`, if `2 * d < r` and `d + 1 < p`, then any degree-`d` element in the kernel
of `lefschetzOp K r` vanishes. -/
theorem lefschetzOp_eq_zero_of_charP_of_lt {K : Type u} [Field K] (p : ℕ) [hp : Fact p.Prime]
    [CharP K p] {r d : ℕ} (hd : 2 * d < r) (hlt : d + 1 < p) {f : BooleanAlg K r}
    (hf : f ∈ degSubmodule K r d) (hker : lefschetzOp K r f = 0) :
    f = 0 := by
  obtain ⟨D⟩ := exists_chainDecomp (K := K) (cap := some p) ⟨hp.out, inferInstance⟩ r
  obtain ⟨α, hα⟩ := D.bijective.2 f
  have hα0 : α = 0 := by
    funext i j
    by_contra hne
    have ⟨hdeg, htop⟩ := chainDecomp_coord_support D α (hα.symm ▸ hf) (hα.symm ▸ hker) i j hne
    rcases D.valid i with h0 | hlenp | ⟨_, hbal⟩ <;> omega
  rw [← hα, hα0, map_zero]

/-- Modular Hard Lefschetz kernel characterization on `BooleanAlg K r`: in prime characteristic
`p`, if `2 * d < r`, then every degree-`d` element in `ker (lefschetzOp K r)` lies in the image of
`lefschetzOp K r ^ (p - 1)` applied to `degSubmodule K r (d - (p - 1))`. -/
theorem mem_range_lefschetzOp_pow_of_charP {K : Type u} [Field K] (p : ℕ) [hp : Fact p.Prime]
    [CharP K p] {r d : ℕ} (hd : 2 * d < r) {f : BooleanAlg K r}
    (hf : f ∈ degSubmodule K r d) (hker : lefschetzOp K r f = 0) :
    ∃ g ∈ degSubmodule K r (d - (p - 1)), (lefschetzOp K r ^ (p - 1)) g = f := by
  classical
  obtain ⟨D⟩ := exists_chainDecomp (K := K) (cap := some p) ⟨hp.out, inferInstance⟩ r
  let := D.fintypeIdx
  obtain ⟨α, hα⟩ := D.bijective.2 f
  have hsupp := chainDecomp_coord_support D α (hα.symm ▸ hf) (hα.symm ▸ hker)
  have hplen : ∀ i (j : Fin (D.chain i).len), α i j ≠ 0 →
      (D.chain i).len = p ∧ (j : ℕ) = p - 1 ∧ (D.chain i).startDeg + (p - 1) = d := by
    intro i j hne
    have ⟨hdeg, htop⟩ := hsupp i j hne
    rcases D.valid i with h0 | hlenp | ⟨_, hbal⟩
    · omega
    · exact ⟨hlenp, by omega, by omega⟩
    · omega
  let g : BooleanAlg K r :=
    ∑ i : D.idx,
      if h : (D.chain i).len = p ∧ (D.chain i).startDeg + (p - 1) = d then
        α i ⟨p - 1, by have := hp.out.pos; omega⟩ • (D.chain i).gen
      else 0
  refine ⟨g, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun i _ ↦ ?_
    split_ifs with h
    · refine Submodule.smul_mem _ _ ?_
      have hstart : (D.chain i).startDeg = d - (p - 1) := by omega
      exact hstart ▸ (D.chain i).gen_mem
    · exact Submodule.zero_mem _
  · rw [← hα]
    simp only [g, map_sum, evalChains, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with h
    · rw [map_smul, Finset.sum_eq_single (⟨p - 1, by have := hp.out.pos; omega⟩ :
          Fin (D.chain i).len)]
      · intro j _ hjne
        by_cases hαz : α i j = 0
        · simp [hαz]
        · exfalso
          have ⟨_, hjval, _⟩ := hplen i j hαz
          exact hjne (Fin.ext hjval)
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [map_zero]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hαz : α i j = 0
      · simp [hαz]
      · exfalso
        have ⟨hlenp, _, hsd⟩ := hplen i j hαz
        exact h ⟨hlenp, hsd⟩

end BooleanAlgebra

end LinearAlgebra.SymplecticLefschetz
