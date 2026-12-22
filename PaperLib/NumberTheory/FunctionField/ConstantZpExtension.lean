module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.GeometricDegree
public import TauCeti.FieldTheory.FunctionField.HolomorphyRing.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic

import Mathlib.FieldTheory.Finite.Extension
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Algebraic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basis
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Fibre
import TauCeti.FieldTheory.FunctionField.ConstantExtension.ResidueField
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.HolomorphyRing.Extension

/-!
# The Constant $\mathbb{Z}_p$-Extension of an Algebraic Function Field

Given an algebraic function field $F / k$ over a finite field $k$ of cardinality $q = |k|$ and a
natural number $p$ (typically a prime), this module develops the finite constant layers, the
constant $\mathbb{Z}_p$-tower inside `AlgebraicClosure F`, and its holomorphy ring of integers:

* `FunctionField.constantExtensionFiniteLayer`: the finite constant layer
  $\kappa_n^{(p)} = \{x \in \overline{F} \mid x^{q^{p^n}} = x\} \subseteq \overline{F}$ as an
  `IntermediateField k (AlgebraicClosure F)`, splitting $X^{q^{p^n}} - X$ over $k$ with
  cardinality $q^{p^n}$, degree $p^n$, and cyclic Galois group of order $p^n$ when $p \ne 0$.
* `FunctionField.constantZpExtensionLayer`: the $n$-th function field layer
  $F_n^{(p)} = F \cdot \kappa_n^{(p)}$ inside `AlgebraicClosure F`, with exact constant field
  $\kappa_n^{(p)}$, preserving the function field property and exactness of constants, and
  admitting a unique rational place $P_{\infty, n}$ lying over any rational place $P_\infty$ of
  $F / k$.
* `FunctionField.constantZpExtension`: the union $F_\infty^{(p)} = \bigsqcup_n F_n^{(p)}$ as an
  `IntermediateField F (AlgebraicClosure F)`.
* `FunctionField.constantZpExtensionIntegers`: the integral closure of the holomorphy ring
  $\mathcal{O}_{\{P_\infty\}^c} \subseteq F$ inside $F_\infty^{(p)}$, characterized as the union
  of the layer holomorphy rings $\mathcal{O}_{\{P_{\infty, n}\}^c}$ over all $n \in \mathbb{N}$,
  together with the characterization of elements of $F_\infty^{(p)}$ algebraic over $k$.

## Main declarations

* `FunctionField.constantExtensionFiniteLayer`, `FunctionField.constantExtensionFiniteLayer_zero`,
  `FunctionField.constantExtensionFiniteLayer_mono`,
  `FunctionField.isSplittingField_constantExtensionFiniteLayer`,
  `FunctionField.natCard_constantExtensionFiniteLayer`,
  `FunctionField.finrank_constantExtensionFiniteLayer`,
  `FunctionField.isGalois_constantExtensionFiniteLayer`,
  `FunctionField.isCyclic_gal_constantExtensionFiniteLayer`.
* `FunctionField.constantZpExtensionLayer`,
  `FunctionField.constantCompositum_constantExtensionFiniteLayer_eq_top`,
  `FunctionField.constantZpExtensionLayer_zero`, `FunctionField.constantZpExtensionLayer_mono`,
  `FunctionField.isFunctionField_constantZpExtensionLayer`,
  `FunctionField.isIntegrallyClosedIn_constantZpExtensionLayer`,
  `FunctionField.existsUnique_place_above_constantZpExtensionLayer`.
* `FunctionField.constantZpExtension`, `FunctionField.mem_constantZpExtension_iff`,
  `FunctionField.mem_constantZpExtension_pair_iff`.
* `FunctionField.constantZpExtensionIntegers`,
  `FunctionField.mem_constantZpExtensionIntegers_iff_exists_layer`,
  `FunctionField.mem_constantZpExtensionIntegers_iff_exists_layer_compl`,
  `FunctionField.algebraic_mem_constantZpExtension_iff`.

## References

* Anwesh Ray, *Diophantine equations of the form $Y^n=f(X)$ over function fields*,
  arXiv:2207.03080 (2022) (source licensed under CC BY 4.0).
-/

public section

open TauCeti
open scoped IntermediateField

namespace FunctionField

/-! ### 1. Finite constant field layers -/

section FiniteConstantLayers

variable {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]

private lemma add_pow_natCard_pow (a b : AlgebraicClosure F) (r : ℕ) :
    (a + b) ^ (Nat.card k ^ r) = a ^ (Nat.card k ^ r) + b ^ (Nat.card k ^ r) := by
  classical
  have _ : Fintype k := Fintype.ofFinite k
  have hchar_k : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  obtain ⟨m, -, hcard⟩ := FiniteField.card k (ringChar k)
  have _ : CharP (AlgebraicClosure F) (ringChar k) :=
    charP_of_injective_algebraMap (algebraMap k (AlgebraicClosure F)).injective _
  have _ : ExpChar (AlgebraicClosure F) (ringChar k) := ExpChar.prime hchar_k
  have hpow : Nat.card k ^ r = ringChar k ^ ((m : ℕ) * r) := by
    rw [Nat.card_eq_fintype_card, hcard, ← pow_mul]
  rw [hpow]
  exact add_pow_expChar_pow a b (ringChar k) ((m : ℕ) * r)

private lemma algebraMap_pow_natCard_pow (c : k) (r : ℕ) :
    (algebraMap k (AlgebraicClosure F) c) ^ (Nat.card k ^ r) =
      algebraMap k (AlgebraicClosure F) c := by
  classical
  have _ : Fintype k := Fintype.ofFinite k
  have h1 : c ^ Nat.card k = c := by
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.pow_card c
  rw [← map_pow]
  congr 1
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, pow_mul, ih, h1]

private lemma pow_q_pow_mul {E : Type*} [Monoid E] {q : ℕ} {a : E} {r t : ℕ}
    (ha : a ^ (q ^ r) = a) (ht : 0 < t) :
    a ^ (q ^ (r * t)) = a := by
  rw [pow_mul]
  induction t with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n
    · simpa using ha
    · rw [pow_succ, pow_mul, ih (Nat.succ_pos n), ha]

variable (k F) in
/-- The finite constant field layer $\kappa_n^{(p)}$ inside `AlgebraicClosure F`, consisting of
all elements fixed by the $(p^n)$-th iterate of the $q$-Frobenius $x \mapsto x^{|k|}$. -/
noncomputable def constantExtensionFiniteLayer (p n : ℕ) :
    IntermediateField k (AlgebraicClosure F) where
  carrier := {x : AlgebraicClosure F | x ^ (Nat.card k ^ (p ^ n)) = x}
  mul_mem' {a b} ha hb := by
    change (a * b) ^ (Nat.card k ^ (p ^ n)) = a * b
    rw [mul_pow, ha, hb]
  one_mem' := one_pow _
  add_mem' {a b} ha hb := by
    change (a + b) ^ (Nat.card k ^ (p ^ n)) = a + b
    rw [add_pow_natCard_pow, ha, hb]
  zero_mem' := zero_pow (pow_ne_zero _ Nat.card_pos.ne')
  inv_mem' {a} ha := by
    change a⁻¹ ^ (Nat.card k ^ (p ^ n)) = a⁻¹
    rw [inv_pow, ha]
  algebraMap_mem' c := algebraMap_pow_natCard_pow (k := k) c (p ^ n)

variable (k F) in
/-- Definitional characterization of the carrier of `constantExtensionFiniteLayer`. -/
theorem constantExtensionFiniteLayer_def (p n : ℕ) :
    (constantExtensionFiniteLayer k F p n : Set (AlgebraicClosure F)) =
      {x : AlgebraicClosure F | x ^ (Nat.card k ^ (p ^ n)) = x} := (rfl)

/-- Membership in `constantExtensionFiniteLayer k F p n` is equivalent to being fixed by
`x ↦ x ^ (Nat.card k ^ (p ^ n))`. -/
@[simp, grind =]
theorem mem_constantExtensionFiniteLayer_iff {p n : ℕ} {x : AlgebraicClosure F} :
    x ∈ constantExtensionFiniteLayer k F p n ↔ x ^ (Nat.card k ^ (p ^ n)) = x := by
  rfl

/-- At level `n = 0`, `constantExtensionFiniteLayer k F p 0` equals the base field `⊥`. -/
@[simp]
theorem constantExtensionFiniteLayer_zero (p : ℕ) :
    constantExtensionFiniteLayer k F p 0 = ⊥ := by
  classical
  refine le_antisymm ?_ bot_le
  set q := Nat.card k
  have hq : 1 < q := Finite.one_lt_card
  set f : Polynomial (AlgebraicClosure F) := Polynomial.X ^ q - Polynomial.X
  have hf_deg : f.natDegree = q := Polynomial.natDegree_X_pow_sub_X hq
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hf_deg
    omega
  have _ : Fintype k := Fintype.ofFinite k
  let s : Finset (AlgebraicClosure F) := Finset.univ.image (algebraMap k (AlgebraicClosure F))
  have hs_card : s.card = q := by
    rw [Finset.card_image_of_injective _ (algebraMap k (AlgebraicClosure F)).injective,
      Finset.card_univ]
    exact (Nat.card_eq_fintype_card).symm
  have hs_sub : s ⊆ f.roots.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨c, -, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow]
    dsimp only [q]
    rw [Nat.card_eq_fintype_card, FiniteField.pow_card, sub_self]
  have hroots_card : f.roots.toFinset.card ≤ s.card := by
    calc f.roots.toFinset.card ≤ f.roots.card := Multiset.toFinset_card_le f.roots
      _ ≤ f.natDegree := Polynomial.card_roots' f
      _ = s.card := hf_deg.trans hs_card.symm
  have hroots_eq : f.roots.toFinset = s :=
    (Finset.eq_of_subset_of_card_le hs_sub hroots_card).symm
  intro x hx
  rw [mem_constantExtensionFiniteLayer_iff, pow_zero, pow_one] at hx
  have hx_mem : x ∈ f.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hx, sub_self]
  rw [hroots_eq] at hx_mem
  rcases Finset.mem_image.mp hx_mem with ⟨c, -, rfl⟩
  exact IntermediateField.algebraMap_mem _ c

variable (k F) in
/-- Monotonicity of `constantExtensionFiniteLayer k F p` as a function of `n : ℕ`. -/
theorem constantExtensionFiniteLayer_monotone (p : ℕ) :
    Monotone (constantExtensionFiniteLayer k F p) := by
  intro m n hmn x hx
  rw [mem_constantExtensionFiniteLayer_iff] at hx ⊢
  rcases eq_or_ne p 0 with rfl | hp
  · rcases eq_or_ne m 0 with rfl | hm
    · have h0 : x ∈ constantExtensionFiniteLayer k F 0 0 := hx
      rw [constantExtensionFiniteLayer_zero] at h0
      rcases IntermediateField.mem_bot.mp h0 with ⟨c, rfl⟩
      exact algebraMap_pow_natCard_pow (k := k) c (0 ^ n)
    · have hn : n ≠ 0 := by omega
      simp [zero_pow hm, zero_pow hn] at hx ⊢
  · have hdvd : p ^ m ∣ p ^ n := Nat.pow_dvd_pow p hmn
    rcases hdvd with ⟨t, ht⟩
    have ht_pos : 0 < t :=
      Nat.pos_of_ne_zero fun h0 ↦ pow_ne_zero n hp (by rw [ht, h0, mul_zero])
    rw [ht]
    exact pow_q_pow_mul hx ht_pos

/-- Subfield inclusion `constantExtensionFiniteLayer k F p m ≤ constantExtensionFiniteLayer k F p n`
for `m ≤ n`. -/
theorem constantExtensionFiniteLayer_mono {p m n : ℕ} (hmn : m ≤ n) :
    constantExtensionFiniteLayer k F p m ≤ constantExtensionFiniteLayer k F p n :=
  constantExtensionFiniteLayer_monotone k F p hmn

private lemma X_pow_sub_X_separable_and_ne_zero {r : ℕ} (hr : 0 < r) :
    let f : Polynomial k := Polynomial.X ^ (Nat.card k ^ r) - Polynomial.X
    f.Separable ∧ f ≠ 0 := by
  classical
  set q := Nat.card k
  have hq : 1 < q := Finite.one_lt_card
  have hqr : 1 < q ^ r := one_lt_pow₀ hq hr.ne'
  have _ : Fintype k := Fintype.ofFinite k
  obtain ⟨m, -, hcard⟩ := FiniteField.card k (ringChar k)
  have hchar_dvd : ringChar k ∣ q ^ r := by
    have hq_eq : q = Fintype.card k := Nat.card_eq_fintype_card
    exact dvd_pow (hq_eq.symm ▸ hcard.symm ▸ dvd_pow_self _ m.ne_zero) hr.ne'
  have hqr_zero : ((q ^ r : ℕ) : k) = 0 :=
    (CharP.cast_eq_zero_iff k (ringChar k) _).mpr hchar_dvd
  set f : Polynomial k := Polynomial.X ^ (q ^ r) - Polynomial.X
  have hsep : f.Separable := by
    rw [Polynomial.Separable]
    have hd : f.derivative = -1 := by
      simp only [f, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
        Polynomial.derivative_X, hqr_zero, Polynomial.C_0, zero_mul, zero_sub]
    rw [hd]
    exact isCoprime_one_right.neg_right
  have hdeg : f.natDegree = q ^ r := Polynomial.natDegree_X_pow_sub_X hqr
  have hne : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  exact ⟨hsep, hne⟩

/-- For `p ≠ 0`, `constantExtensionFiniteLayer k F p n` is a splitting field over `k` of
`X ^ (Nat.card k ^ (p ^ n)) - X`. -/
theorem isSplittingField_constantExtensionFiniteLayer {p : ℕ} (hp : p ≠ 0) (n : ℕ) :
    Polynomial.IsSplittingField k (constantExtensionFiniteLayer k F p n)
      (Polynomial.X ^ (Nat.card k ^ (p ^ n)) - Polynomial.X) := by
  have hr : 0 < p ^ n := Nat.pos_of_ne_zero (pow_ne_zero n hp)
  set f : Polynomial k := Polynomial.X ^ (Nat.card k ^ (p ^ n)) - Polynomial.X
  obtain ⟨-, hfne⟩ := X_pow_sub_X_separable_and_ne_zero (k := k) hr
  have hsplits : (f.map (algebraMap k (AlgebraicClosure F))).Splits :=
    IsAlgClosed.splits (f.map (algebraMap k (AlgebraicClosure F)))
  have hadjoin :
      IntermediateField.adjoin k (f.rootSet (AlgebraicClosure F)) =
        constantExtensionFiniteLayer k F p n := by
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr fun x hx ↦ ?_) ?_
    · rw [Polynomial.mem_rootSet] at hx
      have hroot : x ^ (Nat.card k ^ (p ^ n)) = x := by
        simpa only [f, map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero] using hx.2
      exact (mem_constantExtensionFiniteLayer_iff).mpr hroot
    · intro x hx
      refine IntermediateField.subset_adjoin k _ ?_
      rw [Polynomial.mem_rootSet]
      refine ⟨hfne, ?_⟩
      simpa only [f, map_sub, map_pow, Polynomial.aeval_X, sub_eq_zero] using
        (mem_constantExtensionFiniteLayer_iff).mp hx
  have hsplit_adjoin := IntermediateField.adjoin_rootSet_isSplittingField hsplits
  rwa [hadjoin] at hsplit_adjoin

/-- For `p ≠ 0`, `constantExtensionFiniteLayer k F p n` is finite-dimensional over `k`. -/
theorem finiteDimensional_constantExtensionFiniteLayer {p : ℕ} (hp : p ≠ 0) (n : ℕ) :
    FiniteDimensional k (constantExtensionFiniteLayer k F p n) :=
  have := isSplittingField_constantExtensionFiniteLayer (k := k) (F := F) hp n
  Polynomial.IsSplittingField.finiteDimensional
    (constantExtensionFiniteLayer k F p n)
    (Polynomial.X ^ (Nat.card k ^ (p ^ n)) - Polynomial.X)

/-- For `p ≠ 0`, `constantExtensionFiniteLayer k F p n` is a finite field. -/
theorem finite_constantExtensionFiniteLayer {p : ℕ} (hp : p ≠ 0) (n : ℕ) :
    Finite (constantExtensionFiniteLayer k F p n) :=
  have := finiteDimensional_constantExtensionFiniteLayer (k := k) (F := F) hp n
  Module.finite_of_finite k

private lemma natCard_and_finrank_constantExtensionFiniteLayer {p : ℕ} (hp : p ≠ 0) (n : ℕ) :
    Nat.card (constantExtensionFiniteLayer k F p n) = Nat.card k ^ (p ^ n) ∧
      Module.finrank k (constantExtensionFiniteLayer k F p n) = p ^ n := by
  let _ : Fact (Nat.Prime (ringChar k)) := ⟨CharP.char_is_prime k (ringChar k)⟩
  let _ : NeZero (p ^ n) := ⟨pow_ne_zero n hp⟩
  let _ := isSplittingField_constantExtensionFiniteLayer (k := k) (F := F) hp n
  let e : constantExtensionFiniteLayer k F p n ≃ₐ[k]
      FiniteField.Extension k (ringChar k) (p ^ n) :=
    (Polynomial.IsSplittingField.algEquiv (constantExtensionFiniteLayer k F p n)
        (Polynomial.X ^ (Nat.card k ^ (p ^ n)) - Polynomial.X)).trans
      (Polynomial.IsSplittingField.algEquiv
        (FiniteField.Extension k (ringChar k) (p ^ n))
        (Polynomial.X ^ (Nat.card k ^ (p ^ n)) - Polynomial.X)).symm
  refine ⟨?_, ?_⟩
  · rw [Nat.card_congr e.toEquiv]
    exact FiniteField.natCard_extension k (ringChar k) (p ^ n)
  · rw [LinearEquiv.finrank_eq e.toLinearEquiv]
    exact FiniteField.finrank_extension k (ringChar k) (p ^ n)

/-- For `p ≠ 0`, `constantExtensionFiniteLayer k F p n` has cardinality `Nat.card k ^ (p ^ n)`. -/
theorem natCard_constantExtensionFiniteLayer {p : ℕ} (hp : p ≠ 0) (n : ℕ) :
    Nat.card (constantExtensionFiniteLayer k F p n) = Nat.card k ^ (p ^ n) :=
  (natCard_and_finrank_constantExtensionFiniteLayer hp n).1

/-- For `p ≠ 0`, `[constantExtensionFiniteLayer k F p n : k] = p ^ n`. -/
theorem finrank_constantExtensionFiniteLayer {p : ℕ} (hp : p ≠ 0) (n : ℕ) :
    Module.finrank k (constantExtensionFiniteLayer k F p n) = p ^ n :=
  (natCard_and_finrank_constantExtensionFiniteLayer hp n).2

/-- For `p ≠ 0`, `constantExtensionFiniteLayer k F p n` is Galois over `k`. -/
theorem isGalois_constantExtensionFiniteLayer {p : ℕ} (hp : p ≠ 0) (n : ℕ) :
    IsGalois k (constantExtensionFiniteLayer k F p n) :=
  have := isSplittingField_constantExtensionFiniteLayer (k := k) (F := F) hp n
  have hsep := (X_pow_sub_X_separable_and_ne_zero (k := k)
    (Nat.pos_of_ne_zero (pow_ne_zero n hp))).1
  IsGalois.of_separable_splitting_field hsep

/-- For `p ≠ 0`, the Galois group of `constantExtensionFiniteLayer k F p n / k` is cyclic. -/
theorem isCyclic_gal_constantExtensionFiniteLayer {p : ℕ} (hp : p ≠ 0) (n : ℕ) :
    IsCyclic (constantExtensionFiniteLayer k F p n ≃ₐ[k]
      constantExtensionFiniteLayer k F p n) :=
  have := finite_constantExtensionFiniteLayer (k := k) (F := F) hp n
  inferInstance

/-- For `p ≠ 0`, the Galois group of `constantExtensionFiniteLayer k F p n / k` has order
`p ^ n`. -/
theorem natCard_gal_constantExtensionFiniteLayer {p : ℕ} (hp : p ≠ 0) (n : ℕ) :
    Nat.card (constantExtensionFiniteLayer k F p n ≃ₐ[k]
      constantExtensionFiniteLayer k F p n) = p ^ n := by
  have := finiteDimensional_constantExtensionFiniteLayer (k := k) (F := F) hp n
  have := isGalois_constantExtensionFiniteLayer (k := k) (F := F) hp n
  rw [IsGalois.card_aut_eq_finrank]
  exact finrank_constantExtensionFiniteLayer (k := k) (F := F) hp n

end FiniteConstantLayers

/-! ### 2. Function field layers -/

section ConstantZpLayers

variable {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]

variable (k F) in
/-- The $n$-th function field layer $F_n^{(p)} = F \cdot \kappa_n^{(p)}$ inside
`AlgebraicClosure F`. -/
noncomputable def constantZpExtensionLayer (p n : ℕ) :
    IntermediateField F (AlgebraicClosure F) :=
  IntermediateField.adjoin F (constantExtensionFiniteLayer k F p n : Set (AlgebraicClosure F))

variable (k F) in
/-- Definitional formula for `constantZpExtensionLayer`. -/
theorem constantZpExtensionLayer_def (p n : ℕ) :
    constantZpExtensionLayer k F p n =
      IntermediateField.adjoin F
        (constantExtensionFiniteLayer k F p n : Set (AlgebraicClosure F)) :=
  (rfl)

variable (k F) in
/-- `constantZpExtensionLayer k F p n` coincides with the constant compositum
`F · κ_n^(p)` inside `AlgebraicClosure F`. -/
theorem constantZpExtensionLayer_eq_constantCompositum (p n : ℕ) :
    constantZpExtensionLayer k F p n =
      constantCompositum F (constantExtensionFiniteLayer k F p n) (AlgebraicClosure F) := by
  rw [constantZpExtensionLayer_def, constantCompositum_def]
  congr 1
  ext x
  exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.property⟩

/-- Natural `Algebra` structure making `constantZpExtensionLayer k F p n` an extension of
`constantExtensionFiniteLayer k F p n` inside `AlgebraicClosure F`. -/
noncomputable instance instAlgebraConstantExtensionFiniteLayerZpLayer (p n : ℕ) :
    Algebra (constantExtensionFiniteLayer k F p n) (constantZpExtensionLayer k F p n) :=
  ((algebraMap (constantExtensionFiniteLayer k F p n) (AlgebraicClosure F)).codRestrict
    (constantZpExtensionLayer k F p n) fun c ↦
      (constantZpExtensionLayer_def k F p n).symm ▸
        IntermediateField.subset_adjoin F _ c.property).toAlgebra

/-- Coercion to `AlgebraicClosure F` intertwines `algebraMap` from
`constantExtensionFiniteLayer k F p n` to `constantZpExtensionLayer k F p n`. -/
@[simp, grind =]
theorem coe_algebraMap_constantExtensionFiniteLayer_constantZpExtensionLayer (p n : ℕ)
    (c : constantExtensionFiniteLayer k F p n) :
    ((algebraMap (constantExtensionFiniteLayer k F p n)
      (constantZpExtensionLayer k F p n) c : constantZpExtensionLayer k F p n) :
      AlgebraicClosure F) = (c : AlgebraicClosure F) :=
  (rfl)

/-- Scalar tower `constantExtensionFiniteLayer ⊆ constantZpExtensionLayer` inside
`AlgebraicClosure F`. -/
instance instIsScalarTowerConstantLayerZpLayerClosure (p n : ℕ) :
    IsScalarTower (constantExtensionFiniteLayer k F p n)
      (constantZpExtensionLayer k F p n) (AlgebraicClosure F) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- Scalar tower `k ⊆ constantExtensionFiniteLayer ⊆ constantZpExtensionLayer`. -/
instance instIsScalarTowerBaseConstantLayerZpLayer (p n : ℕ) :
    IsScalarTower k (constantExtensionFiniteLayer k F p n)
      (constantZpExtensionLayer k F p n) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl

/-- Scalar tower `k ⊆ constantZpExtensionLayer ⊆ AlgebraicClosure F`. -/
instance instIsScalarTowerBaseZpLayerClosure (p n : ℕ) :
    IsScalarTower k (constantZpExtensionLayer k F p n) (AlgebraicClosure F) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

variable (k F) in
/-- Inside `constantZpExtensionLayer k F p n`, the constant compositum of `F` and
`constantExtensionFiniteLayer k F p n` is the whole field `⊤`. -/
theorem constantCompositum_constantExtensionFiniteLayer_eq_top (p n : ℕ) :
    constantCompositum F (constantExtensionFiniteLayer k F p n)
      (constantZpExtensionLayer k F p n) = ⊤ :=
  (constantCompositum_eq_top_iff F (constantExtensionFiniteLayer k F p n) (AlgebraicClosure F)
    (constantZpExtensionLayer k F p n)).2
    (constantZpExtensionLayer_eq_constantCompositum k F p n).symm

/-- At level `n = 0`, `constantZpExtensionLayer k F p 0` equals `⊥` (i.e. `F`). -/
@[simp]
theorem constantZpExtensionLayer_zero (p : ℕ) :
    constantZpExtensionLayer k F p 0 = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [constantZpExtensionLayer_def, constantExtensionFiniteLayer_zero,
    IntermediateField.adjoin_le_iff]
  rintro x hx
  simp only [SetLike.mem_coe, IntermediateField.mem_bot] at hx ⊢
  rcases hx with ⟨c, rfl⟩
  exact ⟨algebraMap k F c, (IsScalarTower.algebraMap_apply k F (AlgebraicClosure F) c).symm⟩

variable (k F) in
/-- Monotonicity of `constantZpExtensionLayer k F p` as a function of `n : ℕ`. -/
theorem constantZpExtensionLayer_monotone (p : ℕ) :
    Monotone (constantZpExtensionLayer k F p) := by
  intro m n hmn
  rw [constantZpExtensionLayer_def, constantZpExtensionLayer_def]
  exact IntermediateField.adjoin.mono _ _ _ (constantExtensionFiniteLayer_mono hmn)

/-- Subfield inclusion `constantZpExtensionLayer k F p m ≤ constantZpExtensionLayer k F p n`
for `m ≤ n`. -/
theorem constantZpExtensionLayer_mono {p m n : ℕ} (hmn : m ≤ n) :
    constantZpExtensionLayer k F p m ≤ constantZpExtensionLayer k F p n :=
  constantZpExtensionLayer_monotone k F p hmn

/-- For `p ≠ 0`, `constantZpExtensionLayer k F p n` is finite-dimensional over `F`. -/
theorem finiteDimensional_constantZpExtensionLayer {p : ℕ} (hp : p ≠ 0) (n : ℕ) :
    FiniteDimensional F (constantZpExtensionLayer k F p n) :=
  have := finiteDimensional_constantExtensionFiniteLayer (k := k) (F := F) hp n
  finiteDimensional_of_constantCompositum_eq_top (k := k)
    (constantCompositum_constantExtensionFiniteLayer_eq_top k F p n)

/-- For `p ≠ 0`, `constantZpExtensionLayer k F p n` is an algebraic function field over
`constantExtensionFiniteLayer k F p n`. -/
theorem isFunctionField_constantZpExtensionLayer (hF : IsFunctionField k F) {p : ℕ} (hp : p ≠ 0)
    (n : ℕ) :
    IsFunctionField (constantExtensionFiniteLayer k F p n) (constantZpExtensionLayer k F p n) :=
  have := finiteDimensional_constantExtensionFiniteLayer (k := k) (F := F) hp n
  IsFunctionField.of_constantCompositum_eq_top hF
    (constantCompositum_constantExtensionFiniteLayer_eq_top k F p n)

/-- For `p ≠ 0`, if `k` is exact in `F`, then `constantExtensionFiniteLayer k F p n` is exact
in `constantZpExtensionLayer k F p n`. -/
theorem isIntegrallyClosedIn_constantZpExtensionLayer (hex : IsIntegrallyClosedIn k F)
    {p : ℕ} (hp : p ≠ 0) (n : ℕ) :
    IsIntegrallyClosedIn (constantExtensionFiniteLayer k F p n)
      (constantZpExtensionLayer k F p n) :=
  have := finiteDimensional_constantExtensionFiniteLayer (k := k) (F := F) hp n
  have := isGalois_constantExtensionFiniteLayer (k := k) (F := F) hp n
  IsIntegrallyClosedIn.of_constantCompositum_eq_top (k := k) (F := F) hex
    (constantCompositum_constantExtensionFiniteLayer_eq_top k F p n)

omit [Finite k] in
private lemma isIntegrallyClosedIn_of_place_degree_eq_one {P : Place k F}
    (hP : P.degree = 1) : IsIntegrallyClosedIn k F := by
  rw [← algebraicClosure_eq_bot_iff_isIntegrallyClosedIn, ← le_bot_iff]
  intro x hx
  have hx_int : x ∈ P.integers := P.mem_integers_of_mem_algebraicClosure hx
  obtain ⟨c, hc⟩ := (Place.degree_eq_one_iff_forall_exists_valuation_sub_lt_one P).mp hP x hx_int
  have hsub_mem : x - algebraMap k F c ∈ algebraicClosure k F :=
    (algebraicClosure k F).sub_mem hx (IntermediateField.algebraMap_mem _ c)
  have hsub_alg : IsAlgebraic k (x - algebraMap k F c) :=
    mem_algebraicClosure_iff.mp hsub_mem
  have hzero : x - algebraMap k F c = 0 := by
    by_contra hne
    have h1 := P.valuation_eq_one_of_isAlgebraic hsub_alg hne
    rw [h1] at hc
    exact absurd hc (lt_irrefl _)
  exact IntermediateField.mem_bot.mpr ⟨c, (sub_eq_zero.mp hzero).symm⟩

/-- Every rational place `Pinf` of `F / k` (`Pinf.degree = 1`) has a unique place `Q` of
`constantZpExtensionLayer k F p n` lying over it. -/
theorem existsUnique_place_above_constantZpExtensionLayer (hF : IsFunctionField k F)
    {p : ℕ} (hp : p ≠ 0) {Pinf : Place k F} (hP : Pinf.degree = 1) (n : ℕ) :
    ∃! Q : Place (constantExtensionFiniteLayer k F p n) (constantZpExtensionLayer k F p n),
      Q.restrict k F = Pinf :=
  have := finiteDimensional_constantExtensionFiniteLayer (k := k) (F := F) hp n
  Place.existsUnique_restrict_eq_of_degree_eq_one_of_constantCompositum_eq_top hF
    (constantCompositum_constantExtensionFiniteLayer_eq_top k F p n) hP

/-- Any place `Q` of `constantZpExtensionLayer k F p n` lying over a rational place `Pinf`
(`Pinf.degree = 1`) is itself rational (`Q.degree = 1`). -/
theorem degree_eq_one_of_restrict_eq_constantZpExtensionLayer (hF : IsFunctionField k F)
    {p : ℕ} (hp : p ≠ 0) {Pinf : Place k F} (hP : Pinf.degree = 1) {n : ℕ}
    {Q : Place (constantExtensionFiniteLayer k F p n) (constantZpExtensionLayer k F p n)}
    (hQ : Q.restrict k F = Pinf) : Q.degree = 1 := by
  have hex : IsIntegrallyClosedIn k F := isIntegrallyClosedIn_of_place_degree_eq_one hP
  have := finiteDimensional_constantExtensionFiniteLayer (k := k) (F := F) hp n
  have := isGalois_constantExtensionFiniteLayer (k := k) (F := F) hp n
  have hQ_phi : (Q.restrict k F).ResidueField →ₐ[k] constantExtensionFiniteLayer k F p n := by
    rw [hQ]
    exact (Algebra.ofId k _).comp (Pinf.residueFieldEquivOfDegreeEqOne hP).symm.toAlgHom
  exact Place.degree_eq_one_of_constantCompositum_eq_top hF hex
    (constantCompositum_constantExtensionFiniteLayer_eq_top k F p n) Q hQ_phi

/-- Combined uniqueness and degree-one characterization of the place lying over a rational place
`Pinf`. -/
theorem existsUnique_place_above_constantZpExtensionLayer_and_degree_eq_one
    (hF : IsFunctionField k F) {p : ℕ} (hp : p ≠ 0) {Pinf : Place k F} (hP : Pinf.degree = 1)
    (n : ℕ) :
    ∃! Q : Place (constantExtensionFiniteLayer k F p n) (constantZpExtensionLayer k F p n),
      Q.restrict k F = Pinf ∧ Q.degree = 1 := by
  obtain ⟨Q, hQ, huniq⟩ :=
    existsUnique_place_above_constantZpExtensionLayer hF hp hP n
  refine ⟨Q, ⟨hQ, degree_eq_one_of_restrict_eq_constantZpExtensionLayer hF hp hP hQ⟩, ?_⟩
  rintro Q' ⟨hQ', -⟩
  exact huniq Q' hQ'

/-- The unique place `P_{∞, n}` of `constantZpExtensionLayer k F p n` lying over a rational place
`Pinf` of `F / k`. -/
noncomputable def placeAboveConstantZpExtensionLayer (hF : IsFunctionField k F) {p : ℕ}
    (hp : p ≠ 0) {Pinf : Place k F} (hP : Pinf.degree = 1) (n : ℕ) :
    Place (constantExtensionFiniteLayer k F p n) (constantZpExtensionLayer k F p n) :=
  (existsUnique_place_above_constantZpExtensionLayer hF hp hP n).choose

/-- Restriction of `placeAboveConstantZpExtensionLayer` down to `F / k` equals `Pinf`. -/
@[simp]
theorem placeAboveConstantZpExtensionLayer_restrict (hF : IsFunctionField k F) {p : ℕ}
    (hp : p ≠ 0) {Pinf : Place k F} (hP : Pinf.degree = 1) (n : ℕ) :
    (placeAboveConstantZpExtensionLayer hF hp hP n).restrict k F = Pinf :=
  (existsUnique_place_above_constantZpExtensionLayer hF hp hP n).choose_spec.1

/-- `placeAboveConstantZpExtensionLayer` has degree `1`. -/
@[simp]
theorem placeAboveConstantZpExtensionLayer_degree (hF : IsFunctionField k F) {p : ℕ}
    (hp : p ≠ 0) {Pinf : Place k F} (hP : Pinf.degree = 1) (n : ℕ) :
    (placeAboveConstantZpExtensionLayer hF hp hP n).degree = 1 :=
  degree_eq_one_of_restrict_eq_constantZpExtensionLayer hF hp hP
    (placeAboveConstantZpExtensionLayer_restrict hF hp hP n)

/-- Uniqueness characterization of `placeAboveConstantZpExtensionLayer`. -/
theorem eq_placeAboveConstantZpExtensionLayer_of_restrict_eq (hF : IsFunctionField k F) {p : ℕ}
    (hp : p ≠ 0) {Pinf : Place k F} (hP : Pinf.degree = 1) {n : ℕ}
    {Q : Place (constantExtensionFiniteLayer k F p n) (constantZpExtensionLayer k F p n)}
    (hQ : Q.restrict k F = Pinf) :
    Q = placeAboveConstantZpExtensionLayer hF hp hP n :=
  (existsUnique_place_above_constantZpExtensionLayer hF hp hP n).choose_spec.2 Q hQ

end ConstantZpLayers

/-! ### 3. The constant $\mathbb{Z}_p$-extension -/

section ConstantZpTower

variable {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]

variable (k F) in
/-- The constant $\mathbb{Z}_p$-extension $F_\infty^{(p)} = \bigcup_{n \in \mathbb{N}} F_n^{(p)}$
inside `AlgebraicClosure F`. -/
noncomputable def constantZpExtension (p : ℕ) : IntermediateField F (AlgebraicClosure F) :=
  ⨆ n : ℕ, constantZpExtensionLayer k F p n

variable (k F) in
/-- Definitional characterization of `constantZpExtension`. -/
theorem constantZpExtension_def (p : ℕ) :
    constantZpExtension k F p = ⨆ n : ℕ, constantZpExtensionLayer k F p n := (rfl)

variable (k F) in
/-- Every finite layer `constantZpExtensionLayer k F p n` lies in `constantZpExtension k F p`. -/
theorem constantZpExtensionLayer_le_constantZpExtension (p n : ℕ) :
    constantZpExtensionLayer k F p n ≤ constantZpExtension k F p :=
  le_iSup (constantZpExtensionLayer k F p) n

/-- Membership in `constantZpExtension k F p` is equivalent to membership in some finite layer
`constantZpExtensionLayer k F p n`. -/
theorem mem_constantZpExtension_iff {p : ℕ} {x : AlgebraicClosure F} :
    x ∈ constantZpExtension k F p ↔ ∃ n : ℕ, x ∈ constantZpExtensionLayer k F p n := by
  rw [constantZpExtension_def, ← IntermediateField.mem_toSubfield,
    IntermediateField.iSup_toSubfield]
  exact Subfield.mem_iSup_of_directed (fun m n ↦
    ⟨max m n, constantZpExtensionLayer_mono (le_max_left m n),
      constantZpExtensionLayer_mono (le_max_right m n)⟩)

/-- Any two elements of `constantZpExtension k F p` lie in a common finite layer
`constantZpExtensionLayer k F p n`. -/
theorem mem_constantZpExtension_pair_iff {p : ℕ} {x y : AlgebraicClosure F} :
    x ∈ constantZpExtension k F p ∧ y ∈ constantZpExtension k F p ↔
      ∃ n : ℕ, x ∈ constantZpExtensionLayer k F p n ∧ y ∈ constantZpExtensionLayer k F p n := by
  constructor
  · rintro ⟨hx, hy⟩
    obtain ⟨m, hm⟩ := mem_constantZpExtension_iff.mp hx
    obtain ⟨n, hn⟩ := mem_constantZpExtension_iff.mp hy
    exact ⟨max m n, constantZpExtensionLayer_mono (le_max_left m n) hm,
      constantZpExtensionLayer_mono (le_max_right m n) hn⟩
  · rintro ⟨n, hx, hy⟩
    exact ⟨mem_constantZpExtension_iff.mpr ⟨n, hx⟩, mem_constantZpExtension_iff.mpr ⟨n, hy⟩⟩

end ConstantZpTower

/-! ### 4. Holomorphy integers and algebraic constants in the $\mathbb{Z}_p$-extension -/

section ConstantZpIntegersAndConstants

variable {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]

variable (k F) in
/-- The ring of integers of `constantZpExtension k F p` away from `Pinf`, defined as the integral
closure of `TauCeti.holomorphyRing ({Pinf}ᶜ)` in `constantZpExtension k F p`. -/
noncomputable def constantZpExtensionIntegers (p : ℕ) (Pinf : Place k F) :
    Subalgebra ↥(holomorphyRing ({Pinf}ᶜ : Set (Place k F))) (constantZpExtension k F p) :=
  integralClosure ↥(holomorphyRing ({Pinf}ᶜ : Set (Place k F))) (constantZpExtension k F p)

variable (k F) in
/-- Definitional characterization of `constantZpExtensionIntegers`. -/
theorem constantZpExtensionIntegers_def (p : ℕ) (Pinf : Place k F) :
    constantZpExtensionIntegers k F p Pinf =
      integralClosure ↥(holomorphyRing ({Pinf}ᶜ : Set (Place k F))) (constantZpExtension k F p) :=
  (rfl)

/-- Membership in `constantZpExtensionIntegers k F p Pinf` is integrality over
`TauCeti.holomorphyRing ({Pinf}ᶜ)`. -/
@[simp, grind =]
theorem mem_constantZpExtensionIntegers_iff {p : ℕ} {Pinf : Place k F}
    {x : constantZpExtension k F p} :
    x ∈ constantZpExtensionIntegers k F p Pinf ↔
      IsIntegral ↥(holomorphyRing ({Pinf}ᶜ : Set (Place k F))) x := by
  rfl

private noncomputable def layerToConstantZpAlgHom (p n : ℕ) :
    constantZpExtensionLayer k F p n →ₐ[F] constantZpExtension k F p :=
  IntermediateField.inclusion (constantZpExtensionLayer_le_constantZpExtension k F p n)

/-- An element `x : constantZpExtension k F p` belongs to `constantZpExtensionIntegers k F p Pinf`
if and only if it lies in some finite layer `constantZpExtensionLayer k F p n` and is regular at
all places not lying over `Pinf`. -/
theorem mem_constantZpExtensionIntegers_iff_exists_layer (hF : IsFunctionField k F)
    {p : ℕ} (hp : p ≠ 0) {Pinf : Place k F} (x : constantZpExtension k F p) :
    x ∈ constantZpExtensionIntegers k F p Pinf ↔
      ∃ n : ℕ, ∃ y : constantZpExtensionLayer k F p n,
        (y : AlgebraicClosure F) = (x : AlgebraicClosure F) ∧
        y ∈ holomorphyRing
          {Q : Place (constantExtensionFiniteLayer k F p n)
            (constantZpExtensionLayer k F p n) | Q.restrict k F ≠ Pinf} := by
  let R := ↥(holomorphyRing ({Pinf}ᶜ : Set (Place k F)))
  constructor
  · intro hx
    rw [mem_constantZpExtensionIntegers_iff] at hx
    obtain ⟨n, hxn⟩ := mem_constantZpExtension_iff.mp x.property
    let y : constantZpExtensionLayer k F p n := ⟨x.val, hxn⟩
    have hyx : layerToConstantZpAlgHom (k := k) (F := F) p n y = x := Subtype.ext rfl
    have hy_int : IsIntegral R y := by
      have hx' : IsIntegral R (layerToConstantZpAlgHom (k := k) (F := F) p n y) := by
        simpa [hyx] using hx
      have hring : IsIntegral R y ↔
          IsIntegral R (layerToConstantZpAlgHom (k := k) (F := F) p n y) := by
        let ι : constantZpExtensionLayer k F p n →ₐ[R] constantZpExtension k F p :=
          { (layerToConstantZpAlgHom (k := k) (F := F) p n).toRingHom with
            commutes' := fun r ↦ by
              apply Subtype.ext
              rfl }
        exact (isIntegral_algHom_iff ι (IntermediateField.inclusion_injective _)).symm
      exact hring.mpr hx'
    have _ := finiteDimensional_constantExtensionFiniteLayer (k := k) (F := F) hp n
    have hFn : IsFunctionField (constantExtensionFiniteLayer k F p n)
        (constantZpExtensionLayer k F p n) :=
      isFunctionField_constantZpExtensionLayer hF hp n
    have hy_hol := (mem_holomorphyRing_setOf_restrict_mem_iff_isIntegral hF hFn
      (S := ({Pinf}ᶜ : Set (Place k F))) (z := y)).mpr hy_int
    refine ⟨n, y, rfl, ?_⟩
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hy_hol
  · rintro ⟨n, y, hyx, hy_hol⟩
    have _ := finiteDimensional_constantExtensionFiniteLayer (k := k) (F := F) hp n
    have hFn : IsFunctionField (constantExtensionFiniteLayer k F p n)
        (constantZpExtensionLayer k F p n) :=
      isFunctionField_constantZpExtensionLayer hF hp n
    have hy_int : IsIntegral R y :=
      (mem_holomorphyRing_setOf_restrict_mem_iff_isIntegral hF hFn
        (S := ({Pinf}ᶜ : Set (Place k F))) (z := y)).mp (by
          simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hy_hol)
    let ι : constantZpExtensionLayer k F p n →ₐ[R] constantZpExtension k F p :=
      { (layerToConstantZpAlgHom (k := k) (F := F) p n).toRingHom with
        commutes' := fun r ↦ by
          apply Subtype.ext
          rfl }
    have hιy : ι y = x := Subtype.ext hyx
    rw [mem_constantZpExtensionIntegers_iff, ← hιy]
    exact hy_int.map ι

/-- When `Pinf` is rational (`Pinf.degree = 1`), `x ∈ constantZpExtensionIntegers k F p Pinf` if
and only if `x` lies in `holomorphyRing {placeAboveConstantZpExtensionLayer ... n}ᶜ` at some
finite layer `n`. -/
theorem mem_constantZpExtensionIntegers_iff_exists_layer_compl (hF : IsFunctionField k F)
    {p : ℕ} (hp : p ≠ 0) {Pinf : Place k F} (hP : Pinf.degree = 1)
    (x : constantZpExtension k F p) :
    x ∈ constantZpExtensionIntegers k F p Pinf ↔
      ∃ n : ℕ, ∃ y : constantZpExtensionLayer k F p n,
        (y : AlgebraicClosure F) = (x : AlgebraicClosure F) ∧
        y ∈ holomorphyRing
          ({placeAboveConstantZpExtensionLayer hF hp hP n}ᶜ :
            Set (Place (constantExtensionFiniteLayer k F p n)
              (constantZpExtensionLayer k F p n))) := by
  rw [mem_constantZpExtensionIntegers_iff_exists_layer hF hp x]
  refine exists_congr fun n ↦ exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
  have hset :
      {Q : Place (constantExtensionFiniteLayer k F p n) (constantZpExtensionLayer k F p n) |
        Q.restrict k F ≠ Pinf} =
        ({placeAboveConstantZpExtensionLayer hF hp hP n}ᶜ :
          Set (Place (constantExtensionFiniteLayer k F p n)
            (constantZpExtensionLayer k F p n))) := by
    ext Q
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff, ne_eq]
    constructor
    · intro hne heq
      apply hne
      rw [heq, placeAboveConstantZpExtensionLayer_restrict]
    · intro hne heq
      exact hne (eq_placeAboveConstantZpExtensionLayer_of_restrict_eq hF hp hP heq)
  rw [hset]

/-- When `k` is exact in `F` and `p ≠ 0`, an element `x` of `constantZpExtension k F p` is
algebraic over `k` if and only if it belongs to some finite constant layer
`constantExtensionFiniteLayer k F p n`. -/
theorem algebraic_mem_constantZpExtension_iff (hex : IsIntegrallyClosedIn k F)
    {p : ℕ} (hp : p ≠ 0) (x : constantZpExtension k F p) :
    IsAlgebraic k (x : AlgebraicClosure F) ↔
      ∃ n : ℕ, (x : AlgebraicClosure F) ∈ constantExtensionFiniteLayer k F p n := by
  constructor
  · intro hx_alg
    obtain ⟨n, hxn⟩ := mem_constantZpExtension_iff.mp x.property
    let y : constantZpExtensionLayer k F p n := ⟨x.val, hxn⟩
    have hy_alg_k : IsAlgebraic k y := by
      have hinj : Function.Injective
          (algebraMap (constantZpExtensionLayer k F p n) (AlgebraicClosure F)) :=
        Subtype.val_injective
      rw [← isAlgebraic_algHom_iff
        (IsScalarTower.toAlgHom k (constantZpExtensionLayer k F p n) (AlgebraicClosure F)) hinj]
      exact hx_alg
    have hy_alg_kn : IsAlgebraic (constantExtensionFiniteLayer k F p n) y :=
      hy_alg_k.tower_top (constantExtensionFiniteLayer k F p n)
    have hex_n := isIntegrallyClosedIn_constantZpExtensionLayer hex hp n
    obtain ⟨c, hc⟩ :=
      (isIntegrallyClosedIn_iff_forall_isAlgebraic.mp hex_n) y hy_alg_kn
    refine ⟨n, ?_⟩
    have hcx : (c : AlgebraicClosure F) = (x : AlgebraicClosure F) := by
      have := congrArg Subtype.val hc
      simpa only [coe_algebraMap_constantExtensionFiniteLayer_constantZpExtensionLayer] using this
    rw [← hcx]
    exact c.property
  · rintro ⟨n, hxn⟩
    have _ : FiniteDimensional k (constantExtensionFiniteLayer k F p n) :=
      finiteDimensional_constantExtensionFiniteLayer hp n
    have hc_alg : IsAlgebraic k (⟨x.val, hxn⟩ : constantExtensionFiniteLayer k F p n) :=
      Algebra.IsAlgebraic.isAlgebraic _
    exact hc_alg.algHom
      (IsScalarTower.toAlgHom k (constantExtensionFiniteLayer k F p n) (AlgebraicClosure F))

end ConstantZpIntegersAndConstants

end FunctionField
