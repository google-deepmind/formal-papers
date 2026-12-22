module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Standard Alternating Identities, Grassmann Algebras, and Staircase Lower Bounds

This module develops the multilinear and alternating calculus of the standard polynomial identity
$S_d(x_0, \dots, x_{d-1}) = \sum_{\sigma \in \mathfrak{S}_d} \mathrm{sgn}(\sigma)\,
x_{\sigma(0)} \cdots x_{\sigma(d-1)}$ over associative rings and algebras, together with three
foundational applications in polynomial-identity (PI) ring theory:

1. **Standard identities and Laplace calculus**: `Algebra.standardIdentity`, bundled multilinear
   maps `Algebra.standardMultilinearMap`, and universal polynomials `FreeAlgebra.standardPoly`;
   homomorphism pushforward, permutation skew-symmetry, characteristic-free alternation, pigeonhole
   rank vanishing, even-degree central vanishing, first-factor Laplace expansion, upward degree
   monotonicity, and opposite-ring parity.
2. **Krakowski--Regev Grassmann identities**: in `ExteriorAlgebra R M` over any commutative ring
   `R`, degree-two generator products and all additive commutators `⁅x, y⁆` are central, yielding
   the triple-commutator identity `⁅⁅x, y⁆, z⁆ = 0`, whereas `ExteriorAlgebra R (ℕ →₀ R)` over any
   nontrivial characteristic-zero commutative ring satisfies no standard identity `S_d = 0`.
3. **Staircase lower bounds and `2 × 2` matrix identities**: the matrix-unit staircase
   `Matrix.staircaseSeq` (`1 ≤ d < 2 * n`) isolates the identity permutation in `Matrix (Fin n)
   (Fin n) R`, ruling out nonzero multilinear identities of degree `< 2 * n`. In size `2 × 2`,
   Cayley--Hamilton and trace cyclicity yield Hall's identity `⁅⁅X, Y⁆ ^ 2, Z⁆ = 0` alongside
   `S_4 = 0`.

## Main declarations

- `Algebra.standardIdentity`, `Algebra.standardMultilinearMap`, `FreeAlgebra.standardPoly`:
  ring-level, bundled multilinear, and universal free-algebra standard alternating polynomials.
- `Algebra.standardIdentity_comp_perm`, `Algebra.standardIdentity_eq_zero_of_eq`,
  `Algebra.standardIdentity_eq_zero_of_mem_span_finset_card_lt`,
  `Algebra.standardIdentity_eq_zero_of_finrank_lt`, `Algebra.standardIdentity_even_of_commute`:
  skew-symmetry, characteristic-free alternation, finite-rank vanishing, and even central vanishing.
- `Algebra.standardIdentity_succ`, `Algebra.standardIdentity_eq_zero_of_le`,
  `Algebra.unop_standardIdentity_op`: Laplace expansion, upward monotonicity, and `Aᵐᵒᵖ` parity.
- `ExteriorAlgebra.ι_mul_ι_mem_center`, `ExteriorAlgebra.mem_center_sup_span_center_mul_ι`,
  `ExteriorAlgebra.lie_mem_center`, `ExteriorAlgebra.lie_lie_eq_zero`,
  `ExteriorAlgebra.standardIdentity_ι_single`, `ExteriorAlgebra.exists_standardIdentity_ne_zero`:
  Krakowski--Regev Grassmann commutator centrality and failure of `S_d = 0` in characteristic zero.
- `Matrix.staircaseSeq`, `Matrix.prod_ofFn_staircaseSeq`,
  `Matrix.multilinear_eq_zero_imp_coeff_eq_zero`, `Matrix.standardIdentity_staircaseSeq`,
  `Matrix.exists_standardIdentity_ne_zero_of_lt_two_mul`: `< 2 * n` staircase lower bounds.
- `Matrix.sq_lie_eq_neg_det_smul_one_fin_two`, `Matrix.lie_sq_lie_fin_two`,
  `Matrix.exists_sq_lie_ne_zero_fin_two_int`, `Matrix.standardIdentity_four_fin_two`: `2 × 2` Hall
  and degree-four standard identities.
-/

@[expose] public section

/-! ### Standard Alternating Identities and Universal Standard Polynomials -/

namespace Algebra

section Ring

variable {A : Type*} [Ring A]

/-- The degree-`d` standard alternating polynomial evaluation
$S_d(x_0, \dots, x_{d-1}) = \sum_{\sigma \in \mathfrak{S}_d} \mathrm{sgn}(\sigma)\,
x_{\sigma(0)} \cdots x_{\sigma(d-1)}$ on a `d`-tuple `x : Fin d → A` in an associative ring `A`. -/
def standardIdentity (d : ℕ) (x : Fin d → A) : A :=
  ∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • (List.ofFn fun i : Fin d ↦ x (σ i)).prod

/-- Definitional unfolding of `Algebra.standardIdentity`. -/
theorem standardIdentity_def (d : ℕ) (x : Fin d → A) :
    standardIdentity d x =
      ∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • (List.ofFn fun i : Fin d ↦ x (σ i)).prod := rfl

/-- The degree-`0` standard identity evaluates to `1` on the empty tuple in any ring `A`. -/
@[simp]
theorem standardIdentity_zero (x : Fin 0 → A) : standardIdentity 0 x = 1 := by
  simp [standardIdentity]

/-- The degree-`1` standard identity evaluates to `x 0` in any ring `A`. -/
@[simp]
theorem standardIdentity_one (x : Fin 1 → A) : standardIdentity 1 x = x 0 := by
  simp [standardIdentity]

/-- First-factor Laplace expansion
$S_{d+1}(x_0, \dots, x_d) = \sum_{k=0}^d (-1)^k x_k\,
S_d(x_0, \dots, \widehat{x_k}, \dots, x_d)$. -/
theorem standardIdentity_succ (d : ℕ) (x : Fin (d + 1) → A) :
    standardIdentity (d + 1) x =
      ∑ k : Fin (d + 1), (-1 : ℤ) ^ (k : ℕ) • (x k * standardIdentity d (k.removeNth x)) := by
  rcases d with _ | n
  · simp [standardIdentity_one, standardIdentity_zero]
  · rw [standardIdentity, ← Equiv.sum_comp Equiv.Perm.decomposeFin'.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [standardIdentity, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Equiv.Perm.decomposeFin'_symm, Equiv.Perm.sign_decomposeFin'Symm, List.ofFn_succ,
      List.prod_cons, Equiv.Perm.decomposeFin'Symm_zero]
    simp only [Equiv.Perm.decomposeFin'Symm_succ, Fin.removeNth_apply, Units.smul_def,
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, mul_smul, mul_smul_comm]

/-- The degree-`2` standard identity evaluates to `x 0 * x 1 - x 1 * x 0` in any ring `A`. -/
@[simp]
theorem standardIdentity_two (x : Fin 2 → A) :
    standardIdentity 2 x = x 0 * x 1 - x 1 * x 0 := by
  rw [standardIdentity_succ, Fin.sum_univ_two]
  simp only [standardIdentity_one, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
    neg_smul, sub_eq_add_neg]; rfl

/-- The degree-two standard identity is the additive ring commutator `⁅x 0, x 1⁆`. -/
theorem standardIdentity_two_eq_lie (x : Fin 2 → A) :
    standardIdentity 2 x = ⁅x 0, x 1⁆ := by
  rw [standardIdentity_two, Ring.lie_def]

end Ring

section Multilinear

variable (R A : Type*) [CommSemiring R] [Ring A] [Algebra R A]

/-- The degree-`d` standard alternating identity bundled as an `R`-multilinear map
`(Fin d → A) →ₘₗ[R] A`. -/
def standardMultilinearMap (d : ℕ) : (Fin d → A) →ₘₗ[R] A :=
  ∑ σ : Equiv.Perm (Fin d),
    Equiv.Perm.sign σ • (MultilinearMap.mkPiAlgebraFin R d A).domDomCongr σ

/-- Definitional expansion of `Algebra.standardMultilinearMap`. -/
theorem standardMultilinearMap_def (d : ℕ) :
    standardMultilinearMap R A d =
      ∑ σ : Equiv.Perm (Fin d),
        Equiv.Perm.sign σ • (MultilinearMap.mkPiAlgebraFin R d A).domDomCongr σ := rfl

/-- Applying `Algebra.standardMultilinearMap R A d` to `x` yields `Algebra.standardIdentity d x`. -/
@[simp]
theorem standardMultilinearMap_apply (d : ℕ) (x : Fin d → A) :
    standardMultilinearMap R A d x = standardIdentity d x := by
  simp [standardMultilinearMap, standardIdentity]

end Multilinear

end Algebra

namespace FreeAlgebra

section CommRing

variable (R : Type*) [CommRing R]

/-- The universal degree-`d` standard alternating polynomial
$\sum_{\sigma \in \mathfrak{S}_d} \mathrm{sgn}(\sigma)\, X_{\sigma(0)} \cdots X_{\sigma(d-1)}$
in `FreeAlgebra R (Fin d)`. -/
def standardPoly (d : ℕ) : FreeAlgebra R (Fin d) :=
  ∑ σ : Equiv.Perm (Fin d),
    Equiv.Perm.sign σ • (List.ofFn fun i : Fin d ↦ FreeAlgebra.ι R (σ i)).prod

/-- Definitional expansion of `FreeAlgebra.standardPoly` in `FreeAlgebra R (Fin d)`. -/
theorem standardPoly_def (d : ℕ) :
    standardPoly R d =
      ∑ σ : Equiv.Perm (Fin d),
        Equiv.Perm.sign σ • (List.ofFn fun i : Fin d ↦ FreeAlgebra.ι R (σ i)).prod := rfl

/-- Lifting `FreeAlgebra.standardPoly R d` along `x` yields `Algebra.standardIdentity d x`. -/
@[simp]
theorem lift_standardPoly {A : Type*} [Ring A] [Algebra R A] (d : ℕ) (x : Fin d → A) :
    FreeAlgebra.lift R x (standardPoly R d) = Algebra.standardIdentity d x := by
  rw [standardPoly_def, Algebra.standardIdentity_def, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul, map_list_prod, List.map_ofFn]
  congr 2; ext i; simp

end CommRing

end FreeAlgebra

/-! ### Multilinearity, Alternation, Spanning Bounds, and Parity Calculus -/

namespace RingHom

/-- Any ring homomorphism preserves the standard alternating identity. -/
theorem map_standardIdentity {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (d : ℕ)
    (x : Fin d → A) :
    f (Algebra.standardIdentity d x) = Algebra.standardIdentity d (f ∘ x) := by
  rw [Algebra.standardIdentity_def, Algebra.standardIdentity_def, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul, map_list_prod, List.map_ofFn]; rfl

end RingHom

namespace AlgHom

/-- Any algebra homomorphism preserves the standard alternating identity. -/
theorem map_standardIdentity {R A B : Type*} [CommSemiring R] [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (d : ℕ) (x : Fin d → A) :
    f (Algebra.standardIdentity d x) = Algebra.standardIdentity d (f ∘ x) :=
  f.toRingHom.map_standardIdentity d x

end AlgHom

namespace Algebra

section UpdateRing

variable {A : Type*} [Ring A] {d : ℕ}

/-- Coordinatewise additivity of `Algebra.standardIdentity` in any ring `A`. -/
theorem standardIdentity_update_add (x : Fin d → A) (i : Fin d) (a b : A) :
    standardIdentity d (Function.update x i (a + b)) =
      standardIdentity d (Function.update x i a) + standardIdentity d (Function.update x i b) := by
  simpa only [standardMultilinearMap_apply] using
    (standardMultilinearMap ℤ A d).map_update_add x i a b

/-- Vanishing of `Algebra.standardIdentity` when any coordinate is updated to `0`. -/
@[simp]
theorem standardIdentity_update_zero (x : Fin d → A) (i : Fin d) :
    standardIdentity d (Function.update x i 0) = 0 := by
  simpa only [standardMultilinearMap_apply] using
    (standardMultilinearMap ℤ A d).map_update_zero x i

/-- Coordinatewise negation linearity of `Algebra.standardIdentity` in any ring `A`. -/
theorem standardIdentity_update_neg (x : Fin d → A) (i : Fin d) (a : A) :
    standardIdentity d (Function.update x i (-a)) =
      -standardIdentity d (Function.update x i a) := by
  simpa only [standardMultilinearMap_apply] using
    (standardMultilinearMap ℤ A d).map_update_neg x i a

/-- Coordinatewise subtraction linearity of `Algebra.standardIdentity` in any ring `A`. -/
theorem standardIdentity_update_sub (x : Fin d → A) (i : Fin d) (a b : A) :
    standardIdentity d (Function.update x i (a - b)) =
      standardIdentity d (Function.update x i a) - standardIdentity d (Function.update x i b) := by
  simpa only [standardMultilinearMap_apply] using
    (standardMultilinearMap ℤ A d).map_update_sub x i a b

end UpdateRing

section UpdateAlgebra

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A] {d : ℕ}

/-- Coordinatewise `R`-scalar homogeneity of `Algebra.standardIdentity` in any `R`-algebra `A`. -/
theorem standardIdentity_update_smul (x : Fin d → A) (i : Fin d)
    (r : R) (a : A) :
    standardIdentity d (Function.update x i (r • a)) =
      r • standardIdentity d (Function.update x i a) := by
  simpa only [standardMultilinearMap_apply, RingHom.id_apply] using
    (standardMultilinearMap R A d).map_update_smul x i r a

end UpdateAlgebra

section AlternationAndRank

variable {A : Type*} [Ring A]

/-- Permuting the arguments of `Algebra.standardIdentity` by `τ : Equiv.Perm (Fin d)` multiplies
the output by `Equiv.Perm.sign τ`. -/
theorem standardIdentity_comp_perm {d : ℕ} (τ : Equiv.Perm (Fin d)) (x : Fin d → A) :
    standardIdentity d (x ∘ τ) = Equiv.Perm.sign τ • standardIdentity d x := by
  rw [standardIdentity, standardIdentity, Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulLeft τ⁻¹)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Equiv.coe_mulLeft, Equiv.Perm.mul_apply, Function.comp_apply, Equiv.Perm.inv_def,
    Equiv.apply_symm_apply, map_mul, Equiv.Perm.sign_symm, mul_smul]

/-- Characteristic-free alternation: if `x i = x j` at distinct indices `i ≠ j`, then
`Algebra.standardIdentity d x = 0` in every associative ring `A` (including characteristic `2`). -/
theorem standardIdentity_eq_zero_of_eq {d : ℕ} {x : Fin d → A} {i j : Fin d}
    (hij : i ≠ j) (h : x i = x j) : standardIdentity d x = 0 := by
  rw [standardIdentity]
  refine Finset.sum_involution (fun σ _ ↦ Equiv.swap i j * σ)
    (fun σ _ ↦ ?_) (fun σ _ _ ↦ (not_congr Equiv.swap_mul_eq_iff).mpr hij)
    (fun σ _ ↦ Finset.mem_univ _) (fun σ _ ↦ Equiv.swap_mul_involutive i j σ)
  have hswap : ∀ m : Fin d, x (Equiv.swap i j m) = x m := fun m ↦ by
    rcases eq_or_ne m i with rfl | hmi
    · simp [h]
    · rcases eq_or_ne m j with rfl | hmj
      · simp [h.symm]
      · simp [Equiv.swap_apply_of_ne_of_ne hmi hmj]
  simp [Equiv.Perm.mul_apply, hswap, map_mul, Equiv.Perm.sign_swap hij]

/-- If `x : Fin d → A` is not injective, then `Algebra.standardIdentity d x = 0`. -/
theorem standardIdentity_eq_zero_of_not_injective {d : ℕ} {x : Fin d → A}
    (h : ¬ Function.Injective x) : standardIdentity d x = 0 := by
  rw [Function.Injective] at h; push Not at h
  obtain ⟨i, j, hij_eq, hij_ne⟩ := h
  exact standardIdentity_eq_zero_of_eq hij_ne hij_eq

/-- If every entry of `x : Fin d → A` lies in the `R`-span of a finite set `s : Finset A` of
cardinality `s.card < d`, then `Algebra.standardIdentity d x = 0`. -/
theorem standardIdentity_eq_zero_of_mem_span_finset_card_lt {R : Type*} [CommSemiring R]
    [Algebra R A] {d : ℕ} {s : Finset A} (hs : s.card < d) {x : Fin d → A}
    (hx : ∀ i, x i ∈ Submodule.span R (s : Set A)) :
    standardIdentity d x = 0 := by
  classical
  have hx' : ∀ i, ∃ c : s → R, ∑ a : s, c a • (a : A) = x i :=
    fun i ↦ Submodule.mem_span_finset'.mp (hx i)
  choose c hc using hx'
  have hfun : x = fun i ↦ ∑ a : s, c i a • (a : A) := funext fun i ↦ (hc i).symm
  rw [← standardMultilinearMap_apply R A d x, hfun, MultilinearMap.map_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hsmul : (standardMultilinearMap R A d fun i ↦ c i (r i) • (r i : A)) =
      (∏ i, c i (r i)) • standardMultilinearMap R A d (fun i ↦ (r i : A)) :=
    MultilinearMap.map_smul_univ (standardMultilinearMap R A d) (fun i ↦ c i (r i))
      (fun i ↦ (r i : A))
  rw [hsmul, standardMultilinearMap_apply]
  have hnot_inj : ¬ Function.Injective (fun i : Fin d ↦ (r i : A)) := by
    intro hinj
    have hr_inj : Function.Injective r := fun i j hij ↦
      hinj (congrArg Subtype.val hij)
    have hle := Fintype.card_le_of_injective r hr_inj
    simp only [Fintype.card_fin, Fintype.card_coe] at hle
    omega
  rw [standardIdentity_eq_zero_of_not_injective hnot_inj, smul_zero]

/-- Any `R`-algebra `A` that is finite and free as an `R`-module of rank `Module.finrank R A < d`
satisfies the standard identity `S_d = 0`. -/
theorem standardIdentity_eq_zero_of_finrank_lt (R : Type*) [CommRing R] [Algebra R A]
    [Module.Free R A] [Module.Finite R A] {d : ℕ} (hd : Module.finrank R A < d)
    (x : Fin d → A) :
    standardIdentity d x = 0 := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton A := Module.subsingleton R A
    exact Subsingleton.elim _ _
  · let b := Module.finBasis R A
    let s : Finset A := Finset.univ.image b
    have hs_card : s.card < d := by
      calc s.card ≤ (Finset.univ : Finset (Fin (Module.finrank R A))).card := Finset.card_image_le
        _ = Module.finrank R A := by simp
        _ < d := hd
    refine standardIdentity_eq_zero_of_mem_span_finset_card_lt (R := R) hs_card fun i ↦ ?_
    have hspan : (s : Set A) = Set.range b := by simp [s]
    rw [hspan, b.span_eq]; trivial

private lemma _root_.List.ofFn_split_pair {α : Type*} {d : ℕ} (f : Fin d → α) {k : ℕ}
    (hk : k + 1 < d) :
    List.ofFn f = (List.ofFn f).take k ++
      (f ⟨k, by omega⟩ :: f ⟨k + 1, hk⟩ :: (List.ofFn f).drop (k + 2)) := by
  have hlen1 : k < (List.ofFn f).length := by simp; omega
  have hlen2 : k + 1 < (List.ofFn f).length := by simp; omega
  conv_lhs => rw [← List.take_append_drop k (List.ofFn f)]
  congr 1; rw [List.drop_eq_getElem_cons hlen1, List.drop_eq_getElem_cons hlen2]; simp

private lemma prod_ofFn_swap_succ {d : ℕ} (f : Fin d → A) (k : ℕ)
    (hk : k + 1 < d) (hcomm : Commute (f ⟨k, by omega⟩) (f ⟨k + 1, hk⟩)) :
    (List.ofFn (f ∘ Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)).prod = (List.ofFn f).prod := by
  let a : Fin d := ⟨k, by omega⟩
  let b : Fin d := ⟨k + 1, hk⟩
  let g := f ∘ Equiv.swap a b
  have htake : (List.ofFn g).take k = (List.ofFn f).take k := by
    refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
    have hjk : j < k := by simp at hj₁; omega
    simp only [g, List.getElem_take, List.getElem_ofFn, Function.comp_apply]
    exact congrArg f (Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp [a]; omega))
      (Fin.ne_of_val_ne (by simp [b]; omega)))
  have hdrop : (List.ofFn g).drop (k + 2) = (List.ofFn f).drop (k + 2) := by
    refine List.ext_getElem (by simp) fun j hj₁ _ ↦ ?_
    simp only [g, List.getElem_drop, List.getElem_ofFn, Function.comp_apply]
    exact congrArg f (Equiv.swap_apply_of_ne_of_ne
      (Fin.ne_of_val_ne (by simp [g] at hj₁; simp [a]; omega))
      (Fin.ne_of_val_ne (by simp [g] at hj₁; simp [b]; omega)))
  rw [List.ofFn_split_pair g hk, List.ofFn_split_pair f hk, htake, hdrop]
  simp only [g, Function.comp_apply, a, b, Equiv.swap_apply_left, Equiv.swap_apply_right,
    List.prod_append, List.prod_cons, ← mul_assoc (f b), ← mul_assoc (f a), hcomm.symm.eq]

private def pairSwapAux {m : ℕ} (q : ℕ) (hq : 2 * q + 1 < m + m) :
    Equiv.Perm (Fin (m + m)) :=
  Equiv.swap ⟨2 * q, by omega⟩ ⟨2 * q + 1, hq⟩

private def pairSwapPerm {m : ℕ} (i : Fin (m + m)) (σ : Equiv.Perm (Fin (m + m))) :
    Equiv.Perm (Fin (m + m)) :=
  pairSwapAux ((σ.symm i).val / 2) (by have := (σ.symm i).isLt; omega)

/-- In any associative ring `A`, an even-degree standard identity vanishes whenever one entry `x i`
commutes with every entry `x j` of the tuple. -/
theorem standardIdentity_even_of_commute {d : ℕ} (hd : Even d) {x : Fin d → A} (i : Fin d)
    (hcomm : ∀ j, Commute (x i) (x j)) :
    standardIdentity d x = 0 := by
  obtain ⟨m, rfl⟩ := hd
  rw [standardIdentity]
  refine Finset.sum_involution (fun σ _ ↦ σ * pairSwapPerm i σ)
    (fun σ _ ↦ ?_) (fun σ _ _ ↦ ?_) (fun σ _ ↦ Finset.mem_univ _) (fun σ _ ↦ ?_)
  · let k := 2 * ((σ.symm i).val / 2)
    have hk : k + 1 < m + m := by have := (σ.symm i).isLt; omega
    let a : Fin (m + m) := ⟨k, by omega⟩
    let b : Fin (m + m) := ⟨k + 1, hk⟩
    have hc : Commute (x (σ a)) (x (σ b)) := by
      rcases (show (σ.symm i).val = k ∨ (σ.symm i).val = k + 1 by omega) with hik | hik
      · have hsa : a = σ.symm i := Fin.ext hik.symm
        rw [hsa, Equiv.apply_symm_apply]; exact hcomm _
      · have hsb : b = σ.symm i := Fin.ext hik.symm
        rw [hsb, Equiv.apply_symm_apply]; exact (hcomm _).symm
    have hprod : (List.ofFn fun j : Fin (m + m) ↦ x ((σ * pairSwapPerm i σ) j)).prod =
        (List.ofFn fun j : Fin (m + m) ↦ x (σ j)).prod :=
      prod_ofFn_swap_succ (x ∘ σ) k hk hc
    have hsign : Equiv.Perm.sign (σ * pairSwapPerm i σ) = -Equiv.Perm.sign σ := by
      rw [map_mul, show pairSwapPerm i σ = Equiv.swap a b from rfl,
        Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by simp [a, b]))]
      simp
    rw [hprod, hsign, Units.neg_smul, add_neg_cancel]
  · let k := 2 * ((σ.symm i).val / 2)
    have hk : k + 1 < m + m := by have := (σ.symm i).isLt; omega
    let a : Fin (m + m) := ⟨k, by omega⟩
    let b : Fin (m + m) := ⟨k + 1, hk⟩
    intro hEq
    have ha := congrArg (fun p : Equiv.Perm (Fin (m + m)) ↦ p a)
      (mul_left_cancel (hEq.trans (mul_one σ).symm))
    rw [show pairSwapPerm i σ = Equiv.swap a b from rfl, Equiv.swap_apply_left,
      Equiv.Perm.one_apply] at ha
    exact Fin.ne_of_val_ne (by simp [a, b]) ha.symm
  · let q := (σ.symm i).val / 2
    let k := 2 * q
    have hk : k + 1 < m + m := by have := (σ.symm i).isLt; omega
    let a : Fin (m + m) := ⟨k, by omega⟩
    let b : Fin (m + m) := ⟨k + 1, hk⟩
    have hsymm : ((σ * pairSwapPerm i σ).symm i).val / 2 = q := by
      have happly : (σ * pairSwapPerm i σ).symm i = Equiv.swap a b (σ.symm i) := by
        simp [Equiv.Perm.mul_def, pairSwapPerm, pairSwapAux, a, b, k, q]
      rw [happly]
      rcases (show (σ.symm i).val = k ∨ (σ.symm i).val = k + 1 by omega) with hik | hik
      · have hs : σ.symm i = a := Fin.ext hik
        rw [hs, Equiv.swap_apply_left]; simp [b, k, q]; omega
      · have hs : σ.symm i = b := Fin.ext hik
        rw [hs, Equiv.swap_apply_right]; simp [a, k, q]
    have hpair_eq : pairSwapPerm i (σ * pairSwapPerm i σ) = pairSwapPerm i σ := by
      have haux : ∀ (q₁ q₂ : ℕ) (hq₁ : 2 * q₁ + 1 < m + m) (hq₂ : 2 * q₂ + 1 < m + m),
          q₁ = q₂ → pairSwapAux q₁ hq₁ = pairSwapAux q₂ hq₂ := by
        rintro q₁ _ _ _ rfl; rfl
      exact haux _ _ _ _ hsymm
    rw [hpair_eq, mul_assoc,
      show pairSwapPerm i σ * pairSwapPerm i σ = 1 from Equiv.swap_mul_self _ _, mul_one]

/-- An even-degree standard identity in an `R`-algebra `A` vanishes whenever one entry belongs to
`Subalgebra.center R A`. -/
theorem standardIdentity_even_of_mem_center {R : Type*} [CommSemiring R] [Algebra R A]
    {d : ℕ} (hd : Even d) {x : Fin d → A} {i : Fin d} (hi : x i ∈ Subalgebra.center R A) :
    standardIdentity d x = 0 :=
  standardIdentity_even_of_commute hd i fun j ↦ (Subalgebra.mem_center_iff.mp hi (x j)).symm

/-- If `S_d = 0` holds for all `d`-tuples in `A`, then `S_{d+1} = 0` holds for all `(d+1)`-tuples in
`A`. -/
theorem standardIdentity_succ_eq_zero_of_forall {d : ℕ}
    (h : ∀ y : Fin d → A, standardIdentity d y = 0) (x : Fin (d + 1) → A) :
    standardIdentity (d + 1) x = 0 := by
  rw [standardIdentity_succ]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [h (k.removeNth x), mul_zero, smul_zero]

/-- Upward monotonicity of standard identities: if `d ≤ m` and `S_d = 0` holds identically on `A`,
then `S_m = 0` holds identically on `A`. -/
theorem standardIdentity_eq_zero_of_le {d m : ℕ} (hdm : d ≤ m)
    (h : ∀ y : Fin d → A, standardIdentity d y = 0) (x : Fin m → A) :
    standardIdentity m x = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hdm
  clear hdm
  induction t with
  | zero => exact h x
  | succ t ih => exact standardIdentity_succ_eq_zero_of_forall ih x

private lemma reverse_ofFn {α : Type*} {d : ℕ} (f : Fin d → α) :
    (List.ofFn f).reverse = List.ofFn (f ∘ Fin.revPerm) := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [List.length_reverse, List.length_ofFn] at hi₁
  simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn, Function.comp_apply,
    Fin.revPerm_apply, Fin.rev]
  congr 1; ext; dsimp; omega

/-- Evaluating `Algebra.standardIdentity` in the opposite ring `Aᵐᵒᵖ` reverses every monomial and
multiplies the standard identity in `A` by `(-1 : ℤ) ^ (d * (d - 1) / 2)`. -/
theorem unop_standardIdentity_op (d : ℕ) (x : Fin d → A) :
    MulOpposite.unop (standardIdentity d (MulOpposite.op ∘ x)) =
      (-1 : ℤ) ^ (d * (d - 1) / 2) • standardIdentity d x := by
  rw [standardIdentity, show MulOpposite.unop = ⇑MulOpposite.opAddEquiv.symm from rfl, map_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin d),
      MulOpposite.opAddEquiv.symm (Equiv.Perm.sign σ •
        (List.ofFn fun i : Fin d ↦ (MulOpposite.op ∘ x) (σ i)).prod) =
      Equiv.Perm.sign σ •
        (List.ofFn fun i : Fin d ↦ x ((σ * (Fin.revPerm : Equiv.Perm (Fin d))) i)).prod :=
    fun σ ↦ by
      rw [Units.smul_def, map_zsmul, ← Units.smul_def]
      congr 1
      change MulOpposite.unop (List.ofFn fun i : Fin d ↦ MulOpposite.op (x (σ i))).prod = _
      rw [MulOpposite.unop_list_prod, List.map_ofFn, reverse_ofFn]
      rfl
  simp_rw [hterm]
  rw [← Equiv.sum_comp (Equiv.mulRight (Fin.revPerm : Equiv.Perm (Fin d)))]
  have hrev_sq : (Fin.revPerm : Equiv.Perm (Fin d)) * Fin.revPerm = 1 := by ext i; simp
  rw [standardIdentity, Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Equiv.coe_mulRight, mul_assoc, hrev_sq, mul_one, map_mul, Fin.sign_revPerm,
    Nat.choose_two_right, mul_comm (Equiv.Perm.sign σ), Units.smul_def,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, mul_smul]

end AlternationAndRank

section CommRing

/-- Every commutative ring satisfies every standard identity `S_d = 0` for `d ≥ 2`. -/
theorem standardIdentity_eq_zero_of_commRing {R : Type*} [CommRing R] {d : ℕ} (hd : 2 ≤ d)
    (x : Fin d → R) :
    standardIdentity d x = 0 := by
  refine standardIdentity_eq_zero_of_le hd (fun y ↦ ?_) x
  rw [standardIdentity_two, mul_comm, sub_self]

end CommRing

end Algebra

/-! ### Krakowski--Regev Grassmann Triple-Commutator Identity and Non-Standardness -/

namespace ExteriorAlgebra

section CenterAndCommutators

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- In any exterior algebra `ExteriorAlgebra R M`, the product of two degree-one generators
`ι R m₁ * ι R m₂` lies in `Subalgebra.center R (ExteriorAlgebra R M)`. -/
theorem ι_mul_ι_mem_center (m₁ m₂ : M) :
    ι R m₁ * ι R m₂ ∈ Subalgebra.center R (ExteriorAlgebra R M) := by
  rw [Subalgebra.mem_center_iff]
  intro y
  induction y using ExteriorAlgebra.induction with
  | algebraMap r => exact Algebra.commutes r _
  | ι n =>
    have h₁ : ι R n * ι R m₁ = -(ι R m₁ * ι R n) :=
      eq_neg_of_add_eq_zero_left (ι_add_mul_swap n m₁)
    have h₂ : ι R n * ι R m₂ = -(ι R m₂ * ι R n) :=
      eq_neg_of_add_eq_zero_left (ι_add_mul_swap n m₂)
    calc
      ι R n * (ι R m₁ * ι R m₂) = (ι R n * ι R m₁) * ι R m₂ := (mul_assoc _ _ _).symm
      _ = -(ι R m₁ * (ι R n * ι R m₂)) := by rw [h₁, neg_mul, mul_assoc]
      _ = (ι R m₁ * ι R m₂) * ι R n := by rw [h₂, mul_neg, neg_neg, mul_assoc]
  | mul a b iha ihb => rw [mul_assoc, ihb, ← mul_assoc, iha, mul_assoc]
  | add a b iha ihb => rw [add_mul, mul_add, iha, ihb]

/-- Every element of `ExteriorAlgebra R M` belongs to the sum of the center
`Subalgebra.center R (ExteriorAlgebra R M)` and the `R`-span of products `z * ι R m` with `z`
central and `m : M`. -/
theorem mem_center_sup_span_center_mul_ι (x : ExteriorAlgebra R M) :
    x ∈ Subalgebra.toSubmodule (Subalgebra.center R (ExteriorAlgebra R M)) ⊔
      Submodule.span R {u : ExteriorAlgebra R M |
        ∃ z ∈ Subalgebra.center R (ExteriorAlgebra R M), ∃ m : M, u = z * ι R m} := by
  let C := Subalgebra.center R (ExteriorAlgebra R M)
  let S : Set (ExteriorAlgebra R M) := {u | ∃ z ∈ C, ∃ m : M, u = z * ι R m}
  let P : Submodule R (ExteriorAlgebra R M) := Subalgebra.toSubmodule C ⊔ Submodule.span R S
  change x ∈ P
  have hmul_ι : ∀ u ∈ P, ∀ m : M, u * ι R m ∈ P := by
    intro u hu m
    obtain ⟨c, hc, v, hv, rfl⟩ := Submodule.mem_sup.mp hu
    rw [add_mul]
    refine add_mem (Submodule.mem_sup_right (Submodule.subset_span ⟨c, hc, m, rfl⟩)) ?_
    refine Submodule.span_induction (fun w hw ↦ ?_) (by simp)
      (fun w₁ w₂ _ _ ih₁ ih₂ ↦ by rw [add_mul]; exact add_mem ih₁ ih₂)
      (fun r w _ ih ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ih) hv
    obtain ⟨z, hz, m₀, rfl⟩ := hw
    rw [mul_assoc]
    exact Submodule.mem_sup_left (C.mul_mem hz (ι_mul_ι_mem_center m₀ m))
  have hmul_P : ∀ a ∈ P, ∀ b, a * b ∈ P := by
    intro a ha b
    induction b using ExteriorAlgebra.induction generalizing a with
    | algebraMap r =>
      rw [← Algebra.commutes r a, ← Algebra.smul_def]
      exact P.smul_mem r ha
    | ι m => exact hmul_ι a ha m
    | add b₁ b₂ ih₁ ih₂ => rw [mul_add]; exact add_mem (ih₁ a ha) (ih₂ a ha)
    | mul b₁ b₂ ih₁ ih₂ => rw [← mul_assoc]; exact ih₂ (a * b₁) (ih₁ a ha)
  simpa using hmul_P 1 (Submodule.mem_sup_left C.one_mem) x

/-- Every additive commutator `⁅x, y⁆ = x * y - y * x` in `ExteriorAlgebra R M` lies in the center
`Subalgebra.center R (ExteriorAlgebra R M)`. -/
theorem lie_mem_center (x y : ExteriorAlgebra R M) :
    ⁅x, y⁆ ∈ Subalgebra.center R (ExteriorAlgebra R M) := by
  let C := Subalgebra.center R (ExteriorAlgebra R M)
  obtain ⟨cx, hcx, vx, hvx, rfl⟩ := Submodule.mem_sup.mp (mem_center_sup_span_center_mul_ι x)
  obtain ⟨cy, hcy, vy, hvy, rfl⟩ := Submodule.mem_sup.mp (mem_center_sup_span_center_mul_ι y)
  have hcx' : ∀ w, cx * w = w * cx := fun w ↦
    (Subalgebra.mem_center_iff.mp (show cx ∈ C from hcx) w).symm
  have hcy' : ∀ w, cy * w = w * cy := fun w ↦
    (Subalgebra.mem_center_iff.mp (show cy ∈ C from hcy) w).symm
  have hred : ⁅cx + vx, cy + vy⁆ = ⁅vx, vy⁆ := by
    simp only [Ring.lie_def, add_mul, mul_add]
    rw [hcx' cy, hcx' vy, hcy' vx]
    abel
  rw [hred]
  have hgen : ∀ zx ∈ C, ∀ zy ∈ C, ∀ mx my : M, ⁅zx * ι R mx, zy * ι R my⁆ ∈ C := by
    intro zx hzx zy hzy mx my
    have hmul : ∀ a b : ExteriorAlgebra R M, b ∈ C → ∀ m₁ m₂ : M,
        (a * ι R m₁) * (b * ι R m₂) = a * b * (ι R m₁ * ι R m₂) := fun a b hb m₁ m₂ ↦ by
      rw [mul_assoc a, ← mul_assoc (ι R m₁), Subalgebra.mem_center_iff.mp hb (ι R m₁)]
      simp [mul_assoc]
    rw [Ring.lie_def, hmul zx zy hzy mx my, hmul zy zx hzx my mx]
    exact C.sub_mem (C.mul_mem (C.mul_mem hzx hzy) (ι_mul_ι_mem_center mx my))
      (C.mul_mem (C.mul_mem hzy hzx) (ι_mul_ι_mem_center my mx))
  refine Submodule.span_induction (fun u hu ↦ ?_)
    (by simp [Ring.lie_def])
    (fun u₁ u₂ _ _ ih₁ ih₂ ↦ by
      rw [show ⁅u₁ + u₂, vy⁆ = ⁅u₁, vy⁆ + ⁅u₂, vy⁆ by
        simp only [Ring.lie_def, add_mul, mul_add]; abel]
      exact C.add_mem ih₁ ih₂)
    (fun r u _ ih ↦ by
      rw [show ⁅r • u, vy⁆ = r • ⁅u, vy⁆ by
        rw [Ring.lie_def, Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]]
      exact C.smul_mem ih r) hvx
  obtain ⟨zx, hzx, mx, rfl⟩ := hu
  refine Submodule.span_induction (fun w hw ↦ ?_)
    (by simp [Ring.lie_def])
    (fun w₁ w₂ _ _ ih₁ ih₂ ↦ by
      rw [show ⁅zx * ι R mx, w₁ + w₂⁆ = ⁅zx * ι R mx, w₁⁆ + ⁅zx * ι R mx, w₂⁆ by
        simp only [Ring.lie_def, mul_add, add_mul]; abel]
      exact C.add_mem ih₁ ih₂)
    (fun r w _ ih ↦ by
      rw [show ⁅zx * ι R mx, r • w⁆ = r • ⁅zx * ι R mx, w⁆ by
        rw [Ring.lie_def, Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]]
      exact C.smul_mem ih r) hvy
  obtain ⟨zy, hzy, my, rfl⟩ := hw
  exact hgen zx hzx zy hzy mx my

/-- **Krakowski--Regev triple-commutator identity**: every exterior algebra `ExteriorAlgebra R M`
satisfies `⁅⁅x, y⁆, z⁆ = 0` identically. -/
@[simp]
theorem lie_lie_eq_zero (x y z : ExteriorAlgebra R M) : ⁅⁅x, y⁆, z⁆ = 0 := by
  rw [Ring.lie_def, sub_eq_zero]; exact (Subalgebra.mem_center_iff.mp (lie_mem_center x y) z).symm

end CenterAndCommutators

section StandardIdentityFailure

variable {R : Type*} [CommRing R]

/-- Evaluating `Algebra.standardIdentity d` on the `d` standard basis generators of
`ExteriorAlgebra R (Fin d → R)` multiplies their ordered exterior product by `d!`. -/
theorem standardIdentity_ι_single (d : ℕ) :
    Algebra.standardIdentity d (fun i : Fin d ↦ ι R (Pi.single i (1 : R))) =
      (d.factorial : R) • (List.ofFn fun i : Fin d ↦ ι R (Pi.single i (1 : R))).prod := by
  rw [Algebra.standardIdentity_def]
  have hterm : ∀ σ : Equiv.Perm (Fin d),
      Equiv.Perm.sign σ • (List.ofFn fun i : Fin d ↦ ι R (Pi.single (σ i) (1 : R))).prod =
        (List.ofFn fun i : Fin d ↦ ι R (Pi.single i (1 : R))).prod := fun σ ↦ by
    have hprod : (List.ofFn fun i : Fin d ↦ ι R (Pi.single (σ i) (1 : R))).prod =
        ιMulti R d ((fun i : Fin d ↦ Pi.single i (1 : R)) ∘ σ) :=
      (ιMulti_apply _).symm
    rw [hprod, AlternatingMap.map_perm, smul_smul, Int.units_mul_self, one_smul, ιMulti_apply]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul R]

/-- Over a characteristic-zero commutative ring `R`, `Algebra.standardIdentity d` is nonzero on the
`d` standard basis generators of `ExteriorAlgebra R (Fin d → R)`. -/
theorem standardIdentity_ι_single_ne_zero [CharZero R] (d : ℕ) :
    Algebra.standardIdentity d (fun i : Fin d ↦ ι R (Pi.single i (1 : R))) ≠ 0 := by
  intro hzero
  rw [standardIdentity_ι_single] at hzero
  let detFamily : ∀ k, (Fin d → R) [⋀^Fin k]→ₗ[R] R := fun k ↦
    if hk : k = d then hk ▸ (Pi.basisFun R (Fin d)).det else 0
  have hdet := congrArg (liftAlternating (R := R) detFamily) hzero
  rw [map_zero, map_smul, ← ιMulti_apply, liftAlternating_apply_ιMulti] at hdet
  have hdet_eval : detFamily d (fun i : Fin d ↦ Pi.single i (1 : R)) = 1 := by
    simp only [detFamily, ↓reduceDIte]
    have hbasis : (fun i : Fin d ↦ Pi.single i (1 : R)) = ⇑(Pi.basisFun R (Fin d)) := by
      ext i j; simp [Pi.basisFun_apply]
    rw [hbasis, Module.Basis.det_self]
  rw [hdet_eval, smul_eq_mul, mul_one] at hdet
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d) hdet

/-- Over a characteristic-zero commutative ring `R`, the standard identity `S_d` does not vanish on
`ExteriorAlgebra R (Fin d → R)`. -/
theorem exists_standardIdentity_ne_zero_fin [CharZero R] (d : ℕ) :
    ∃ x : Fin d → ExteriorAlgebra R (Fin d → R), Algebra.standardIdentity d x ≠ 0 :=
  ⟨fun i ↦ ι R (Pi.single i 1), standardIdentity_ι_single_ne_zero d⟩

/-- Over any characteristic-zero commutative ring `R`, the infinite-rank Grassmann algebra
`ExteriorAlgebra R (ℕ →₀ R)` satisfies the triple-commutator identity `⁅⁅x, y⁆, z⁆ = 0` yet fails
to satisfy `S_d = 0` for every degree `d : ℕ`. -/
theorem exists_standardIdentity_ne_zero [CharZero R] (d : ℕ) :
    ∃ x : Fin d → ExteriorAlgebra R (ℕ →₀ R), Algebra.standardIdentity d x ≠ 0 := by
  let ret : (ℕ →₀ R) →ₗ[R] (Fin d → R) :=
    { toFun := fun f j ↦ f j.val
      map_add' := fun f g ↦ by ext j; simp
      map_smul' := fun r f ↦ by ext j; simp }
  have hret : ∀ i : Fin d, ret (Finsupp.single i.val (1 : R)) = Pi.single i 1 := fun i ↦ by
    ext j
    simp [ret, Finsupp.single_apply, Pi.single_apply, Fin.ext_iff, eq_comm]
  refine ⟨fun i ↦ ι R (Finsupp.single i.val 1), fun hzero ↦ ?_⟩
  have hpush := congrArg (ExteriorAlgebra.map ret) hzero
  rw [map_zero, AlgHom.map_standardIdentity] at hpush
  have hcomp : (ExteriorAlgebra.map ret ∘ fun i : Fin d ↦ ι R (Finsupp.single i.val (1 : R))) =
      fun i : Fin d ↦ ι R (Pi.single i (1 : R)) := by
    ext i; simp [hret i]
  rw [hcomp] at hpush
  exact standardIdentity_ι_single_ne_zero d hpush

end StandardIdentityFailure

end ExteriorAlgebra

/-! ### Staircase Matrix Lower Bounds and `2 × 2` Hall & Standard Identities -/

namespace Matrix

section Staircase

/-- The `d`-step matrix-unit staircase sequence in `Matrix (Fin n) (Fin n) R` (`d < 2 * n`), sending
`k : Fin d` to $E_{\lfloor k/2 \rfloor, \lfloor (k+1)/2 \rfloor}$. -/
def staircaseSeq (R : Type*) [Semiring R] {n d : ℕ} (hd : d < 2 * n) (k : Fin d) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.single ⟨k.val / 2, by omega⟩ ⟨(k.val + 1) / 2, by omega⟩ 1

/-- Definitional formula for `Matrix.staircaseSeq`. -/
theorem staircaseSeq_def (R : Type*) [Semiring R] {n d : ℕ} (hd : d < 2 * n) (k : Fin d) :
    staircaseSeq R hd k = Matrix.single ⟨k.val / 2, by omega⟩ ⟨(k.val + 1) / 2, by omega⟩ 1 :=
  rfl

/-- Along any permutation `σ : Equiv.Perm (Fin d)` (`1 ≤ d < 2 * n`), the ordered product of
`Matrix.staircaseSeq` equals $E_{0, \lfloor d/2 \rfloor}$ when `σ = 1` and `0` otherwise. -/
theorem prod_ofFn_staircaseSeq (R : Type*) [Semiring R] {n d : ℕ} (hd₁ : 1 ≤ d) (hd : d < 2 * n)
    (σ : Equiv.Perm (Fin d)) :
    (List.ofFn fun m : Fin d ↦ staircaseSeq R hd (σ m)).prod =
      if σ = 1 then Matrix.single ⟨0, by omega⟩ ⟨d / 2, by omega⟩ 1 else 0 := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd_pos
    · have hσ : σ = 1 := Subsingleton.elim (α := Equiv.Perm (Fin 1)) σ 1
      rw [hσ]
      simp [staircaseSeq]
    · by_cases hlast : σ (Fin.last d) = Fin.last d
      · let τ : Equiv.Perm (Fin d) :=
          { toFun := fun i ↦ (σ i.castSucc).castPred (by
              intro hEq
              exact Fin.castSucc_ne_last i (σ.injective (hEq.trans hlast.symm)))
            invFun := fun i ↦ (σ.symm i.castSucc).castPred (by
              intro hEq
              have := congrArg σ hEq
              rw [Equiv.apply_symm_apply, hlast] at this
              exact Fin.castSucc_ne_last i this)
            left_inv := fun i ↦ by ext; simp
            right_inv := fun i ↦ by ext; simp }
        have hfx : (fun m : Fin d ↦ staircaseSeq R hd (σ m.castSucc)) =
            (fun m : Fin d ↦ staircaseSeq R (by omega : d < 2 * n) (τ m)) := by
          ext m i j
          simp [staircaseSeq, τ]
        rw [List.ofFn_succ', List.prod_concat, hfx, ih hd_pos (by omega) τ, hlast]
        by_cases hσ1 : σ = 1
        · have hτ1 : τ = 1 := by subst hσ1; ext i; simp [τ]
          simp only [hτ1, hσ1, ↓reduceIte, staircaseSeq, Fin.val_last]
          rw [Matrix.single_mul_single_same, mul_one]
        · have hτ1 : τ ≠ 1 := fun hτ ↦ hσ1 <| by
            ext i; refine Fin.lastCases (by simp [hlast]) (fun j ↦ ?_) i
            simpa [τ] using congrArg (fun p : Equiv.Perm (Fin d) ↦ (p j : ℕ)) hτ
          simp [hτ1, hσ1]
      · have hσ1 : σ ≠ 1 := fun h ↦ hlast (by simp [h])
        simp only [hσ1, ↓reduceIte]
        let p : Fin (d + 1) := σ.symm (Fin.last d)
        have hp_lt : p.val < d := by
          have hp_ne : p ≠ Fin.last d := fun hp ↦ hlast (by simpa [p] using (congrArg σ hp).symm)
          have : p.val ≠ d := fun h ↦ hp_ne (Fin.ext h)
          omega
        let q : Fin (d + 1) := ⟨p.val + 1, by omega⟩
        have hσq_lt : (σ q).val < d := by
          have hqp : σ q ≠ Fin.last d := fun hq ↦ by
            have hqp_eq : q = p := σ.injective (hq.trans (Equiv.apply_symm_apply _ _).symm)
            have : p.val + 1 = p.val := congrArg Fin.val hqp_eq
            omega
          have : (σ q).val ≠ d := fun h ↦ hqp (Fin.ext h)
          omega
        have hmul_zero : staircaseSeq R hd (σ p) * staircaseSeq R hd (σ q) = 0 := by
          rw [show σ p = Fin.last d from Equiv.apply_symm_apply _ _, staircaseSeq, staircaseSeq,
            Matrix.single_mul_single_of_ne]
          intro hEq
          have hval : (d + 1) / 2 = (σ q).val / 2 := congrArg Fin.val hEq
          omega
        rw [List.ofFn_split_pair (fun m : Fin (d + 1) ↦ staircaseSeq R hd (σ m))
          (show p.val + 1 < d + 1 by omega), List.prod_append, List.prod_cons, List.prod_cons]
        change _ * (staircaseSeq R hd (σ p) * (staircaseSeq R hd (σ q) * _)) = 0
        rw [← mul_assoc (staircaseSeq R hd (σ p)), hmul_zero, zero_mul, mul_zero]

/-- **Staircase multilinear lower bound**: if `1 ≤ d < 2 * n` and a multilinear expression
`∑ σ : Equiv.Perm (Fin d), c σ • (List.ofFn fun m ↦ M (σ m)).prod` vanishes on all `d`-tuples in
`Matrix (Fin n) (Fin n) R`, then every coefficient `c τ` is zero. -/
theorem multilinear_eq_zero_imp_coeff_eq_zero {R : Type*} [Semiring R] {n d : ℕ}
    (hd₁ : 1 ≤ d) (hd : d < 2 * n) {c : Equiv.Perm (Fin d) → R}
    (h : ∀ M : Fin d → Matrix (Fin n) (Fin n) R,
      ∑ σ : Equiv.Perm (Fin d), c σ • (List.ofFn fun m : Fin d ↦ M (σ m)).prod = 0)
    (τ : Equiv.Perm (Fin d)) :
    c τ = 0 := by
  have heval := h (staircaseSeq R hd ∘ ⇑(τ⁻¹))
  have hterm : ∀ σ : Equiv.Perm (Fin d),
      c σ • (List.ofFn fun m : Fin d ↦ (staircaseSeq R hd ∘ ⇑(τ⁻¹)) (σ m)).prod =
        if σ = τ then c τ • Matrix.single ⟨0, by omega⟩ ⟨d / 2, by omega⟩ (1 : R) else 0 := by
    intro σ
    change c σ • (List.ofFn fun m : Fin d ↦ staircaseSeq R hd ((τ⁻¹ * σ) m)).prod = _
    rw [prod_ofFn_staircaseSeq R hd₁ hd (τ⁻¹ * σ)]
    by_cases hστ : σ = τ
    · subst hστ; simp
    · have hne : τ⁻¹ * σ ≠ 1 := by
        rw [ne_eq, inv_mul_eq_one]
        exact Ne.symm hστ
      simp [hne, hστ]
  simp_rw [hterm] at heval
  rw [Finset.sum_ite_eq' Finset.univ τ] at heval
  simp only [Finset.mem_univ, ↓reduceIte] at heval
  have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) R ↦
    M ⟨0, by omega⟩ ⟨d / 2, by omega⟩) heval
  simpa [Matrix.single_apply] using hentry

/-- Evaluating `Algebra.standardIdentity d` on `Matrix.staircaseSeq R hd` (`1 ≤ d < 2 * n`) yields
the matrix unit $E_{0, \lfloor d/2 \rfloor}$. -/
@[simp]
theorem standardIdentity_staircaseSeq (R : Type*) [Ring R] {n d : ℕ} (hd₁ : 1 ≤ d)
    (hd : d < 2 * n) :
    Algebra.standardIdentity d (staircaseSeq R hd) =
      Matrix.single ⟨0, by omega⟩ ⟨d / 2, by omega⟩ 1 := by
  rw [Algebra.standardIdentity_def]
  have hterm : ∀ σ : Equiv.Perm (Fin d),
      Equiv.Perm.sign σ • (List.ofFn fun m : Fin d ↦ staircaseSeq R hd (σ m)).prod =
        if σ = 1 then Matrix.single ⟨0, by omega⟩ ⟨d / 2, by omega⟩ 1 else 0 := fun σ ↦ by
    rw [prod_ofFn_staircaseSeq R hd₁ hd σ]
    by_cases hσ : σ = 1
    · subst hσ; simp
    · simp [hσ]
  simp_rw [hterm]
  simp

/-- Over any nontrivial ring `R`, `Matrix (Fin n) (Fin n) R` does not satisfy the standard identity
`S_d = 0` for any `1 ≤ d < 2 * n`. -/
theorem exists_standardIdentity_ne_zero_of_lt_two_mul (R : Type*) [Ring R] [Nontrivial R]
    {n d : ℕ} (hd₁ : 1 ≤ d) (hd : d < 2 * n) :
    ∃ M : Fin d → Matrix (Fin n) (Fin n) R, Algebra.standardIdentity d M ≠ 0 := by
  refine ⟨staircaseSeq R hd, fun hzero ↦ ?_⟩
  rw [standardIdentity_staircaseSeq R hd₁ hd] at hzero
  have hentry := congrArg (fun A : Matrix (Fin n) (Fin n) R ↦
    A ⟨0, by omega⟩ ⟨d / 2, by omega⟩) hzero
  simp only [Matrix.single_apply_same, Matrix.zero_apply] at hentry
  exact one_ne_zero hentry

end Staircase

section FinTwo

variable {R : Type*} [CommRing R]

/-- For `2 × 2` matrices `X, Y` over a commutative ring `R`, the square of the additive commutator
`⁅X, Y⁆ = X * Y - Y * X` is the central scalar matrix `-(⁅X, Y⁆.det • 1)`. -/
theorem sq_lie_eq_neg_det_smul_one_fin_two (X Y : Matrix (Fin 2) (Fin 2) R) :
    ⁅X, Y⁆ ^ 2 = -(⁅X, Y⁆.det • (1 : Matrix (Fin 2) (Fin 2) R)) := by
  have htr : ⁅X, Y⁆.trace = 0 := by
    rw [Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self]
  rw [Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two, htr, zero_smul, zero_sub]

/-- **Hall's identity** for `2 × 2` matrices over any commutative ring `R`: the square of every
additive commutator `⁅X, Y⁆` commutes with every `2 × 2` matrix `Z`. -/
@[simp]
theorem lie_sq_lie_fin_two (X Y Z : Matrix (Fin 2) (Fin 2) R) :
    ⁅⁅X, Y⁆ ^ 2, Z⁆ = 0 := by
  rw [sq_lie_eq_neg_det_smul_one_fin_two, Ring.lie_def]; simp

/-- Non-vacuity witness for Hall's identity over `ℤ`: the elementary matrices `E₀₁` and `E₁₀`
satisfy `⁅E₀₁, E₁₀⁆ ^ 2 = 1 ≠ 0`, so commutator squares in `Matrix (Fin 2) (Fin 2) ℤ` do not
vanish identically. -/
theorem exists_sq_lie_ne_zero_fin_two_int :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℤ, ⁅X, Y⁆ ^ 2 ≠ 0 := by
  let E01 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 1 1
  let E10 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 1 0 1
  refine ⟨E01, E10, fun h ↦ ?_⟩
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) h
  rw [sq_lie_eq_neg_det_smul_one_fin_two] at hentry
  have hdet : ⁅E01, E10⁆.det = -1 := by
    rw [Ring.lie_def, Matrix.det_fin_two]; simp [E01, E10, Matrix.single_mul_single_same]
  rw [hdet] at hentry; simp at hentry

/-- **Amitsur--Levitzki in size two**: `Matrix (Fin 2) (Fin 2) R` over any commutative ring `R`
satisfies the degree-four standard identity `S_4 = 0`. -/
@[simp]
theorem standardIdentity_four_fin_two (M : Fin 4 → Matrix (Fin 2) (Fin 2) R) :
    Algebra.standardIdentity 4 M = 0 := by
  let B : Fin 4 → Matrix (Fin 2) (Fin 2) R :=
    ![1, Matrix.single 0 0 1, Matrix.single 0 1 1, Matrix.single 1 0 1]
  let c : Fin 4 → Fin 4 → R := fun i ↦ ![M i 1 1, M i 0 0 - M i 1 1, M i 0 1, M i 1 0]
  have hM : M = fun i ↦ ∑ a : Fin 4, c i a • B a := by
    ext i p q; rw [Fin.sum_univ_four]; fin_cases p <;> fin_cases q <;> simp [c, B]
  rw [← Algebra.standardMultilinearMap_apply R _ 4 M, hM, MultilinearMap.map_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hsmul : (Algebra.standardMultilinearMap R (Matrix (Fin 2) (Fin 2) R) 4
        fun i ↦ c i (r i) • B (r i)) =
      (∏ i, c i (r i)) •
        Algebra.standardMultilinearMap R (Matrix (Fin 2) (Fin 2) R) 4 (fun i ↦ B (r i)) :=
    MultilinearMap.map_smul_univ _ _ _
  rw [hsmul, Algebra.standardMultilinearMap_apply]
  by_cases h0 : ∃ i : Fin 4, r i = 0
  · obtain ⟨i, hi⟩ := h0
    rw [Algebra.standardIdentity_even_of_commute ⟨2, rfl⟩ i
      (fun j ↦ by simp [hi, B, Commute.one_left]), smul_zero]
  · push Not at h0
    let r' : Fin 4 → {a : Fin 4 // a ≠ 0} := fun i ↦ ⟨r i, h0 i⟩
    have hnot_inj : ¬ Function.Injective (fun j : Fin 4 ↦ B (r j)) := by
      intro hinj
      have hr'_inj : Function.Injective r' := fun i j hij ↦
        hinj (congrArg B (congrArg Subtype.val hij))
      have hcard := Fintype.card_le_of_injective r' hr'_inj
      have hsub : Fintype.card {a : Fin 4 // a ≠ 0} = 3 := by decide
      simp only [Fintype.card_fin, hsub] at hcard
      omega
    rw [Algebra.standardIdentity_eq_zero_of_not_injective hnot_inj, smul_zero]

end FinTwo

end Matrix
