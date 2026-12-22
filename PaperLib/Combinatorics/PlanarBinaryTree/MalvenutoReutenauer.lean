module

public import PaperLib.Algebra.HopfAlgebra.Antipode
public import PaperLib.Combinatorics.PlanarBinaryTree.ShuffleDecomposition

/-!
# The Malvenuto--Reutenauer Hopf Algebra of Permutations

This module develops the universe-polymorphic Malvenuto--Reutenauer connected graded Hopf algebra
of permutations (Malvenuto and Reutenauer, *J. Algebra* **177** (1995), 967--982; Loday and Ronco,
*Adv. Math.* **139** (1998), 293--309) on top of the shuffle-concatenation splitting theory in
`PaperLib.Combinatorics.PlanarBinaryTree.ShuffleDecomposition` under standard Lean axioms.

## Main declarations

- `Equiv.Perm.GradedPerm`, `Equiv.Perm.MalvenutoReutenauer`, `Equiv.Perm.MalvenutoReutenauer.of`,
  `Equiv.Perm.MalvenutoReutenauer.coeff`, `Equiv.Perm.MalvenutoReutenauer.liftLinear`:
  graded permutation basis, coordinate functionals, and universal free-module property.
- `Equiv.Perm.MalvenutoReutenauer.mulLinear`, `Equiv.Perm.MalvenutoReutenauer.instSemiring`,
  `Equiv.Perm.MalvenutoReutenauer.instAlgebra`, `Equiv.Perm.MalvenutoReutenauer.of_mul_of`,
  `Equiv.Perm.MalvenutoReutenauer.not_comm_of_nontrivial`:
  associative unital shifted-shuffle algebra structure and noncommutativity witness.
- `Equiv.Perm.MalvenutoReutenauer.comulLinear`, `Equiv.Perm.MalvenutoReutenauer.counitLinear`,
  `Equiv.Perm.MalvenutoReutenauer.instCoalgebra`, `Equiv.Perm.MalvenutoReutenauer.instBialgebra`,
  `Equiv.Perm.MalvenutoReutenauer.isPrimitiveElem_of_one`,
  `Equiv.Perm.MalvenutoReutenauer.not_cocomm_of_nontrivial`:
  unconcatenation coalgebra, bialgebra compatibility, primitivity, and non-cocommutativity.
- `Equiv.Perm.MalvenutoReutenauer.homogeneousSubmodule`,
  `Equiv.Perm.MalvenutoReutenauer.decomposeLinear`,
  `Equiv.Perm.MalvenutoReutenauer.instGradedAlgebra`, `Equiv.Perm.MalvenutoReutenauer.instRing`,
  `Equiv.Perm.MalvenutoReutenauer.instIsConnectedGraded`,
  `Equiv.Perm.MalvenutoReutenauer.instIsTakeuchiConilpotent`,
- `Equiv.Perm.MalvenutoReutenauer.instHopfAlgebra`,
  `Equiv.Perm.MalvenutoReutenauer.antipode_of_one`:
  connected $\mathbb{N}$-grading, Takeuchi conilpotency, Hopf algebra structure, and degree-$1$
  antipode.

## References

* João N. Esteves, *A Quantization of the Loday-Ronco Hopf Algebra*, arXiv:2109.09680 (2021)
  (source licensed under CC BY 4.0).
-/

public section
open scoped TensorProduct
namespace Equiv.Perm
universe u v

/-! ### 1. Graded permutation basis and the Malvenuto--Reutenauer algebra -/

/-- Graded permutation basis index `(n, σ)` with `σ : Equiv.Perm (Fin n)`. -/
structure GradedPerm : Type where
  /-- Degree `n` of the permutation. -/
  deg : ℕ
  /-- Permutation `σ` on `Fin deg`. -/
  perm : Equiv.Perm (Fin deg)

/-- Computable decidable equality on `Equiv.Perm.GradedPerm`. -/
instance instDecidableEqGradedPerm : DecidableEq GradedPerm :=
  (Equiv.mk (fun p : GradedPerm ↦ (⟨p.deg, p.perm⟩ : Σ n : ℕ, Equiv.Perm (Fin n)))
    (fun p ↦ ⟨p.1, p.2⟩) (fun ⟨_, _⟩ ↦ rfl) (fun ⟨_, _⟩ ↦ rfl)).decidableEq

/-- The Malvenuto--Reutenauer algebra over `R`, spanned freely over `R` by all finite permutations
`(n, σ)` across `n : ℕ`. -/
structure MalvenutoReutenauer (R : Type u) [CommSemiring R] : Type u where
  /-- Underlying finitely supported coefficient function on `GradedPerm`. -/
  toFinsupp : GradedPerm →₀ R

namespace MalvenutoReutenauer

section Module
variable {R : Type u} [CommSemiring R]

/-- Additive commutative monoid structure on `MalvenutoReutenauer R`. -/
noncomputable instance instAddCommMonoid : AddCommMonoid (MalvenutoReutenauer R) where
  zero := ⟨0⟩
  add x y := ⟨x.toFinsupp + y.toFinsupp⟩
  nsmul n x := ⟨n • x.toFinsupp⟩
  add_assoc x y z := congrArg mk (add_assoc x.toFinsupp y.toFinsupp z.toFinsupp)
  zero_add x := congrArg mk (zero_add x.toFinsupp)
  add_zero x := congrArg mk (add_zero x.toFinsupp)
  nsmul_zero x := congrArg mk (zero_nsmul x.toFinsupp)
  nsmul_succ n x := congrArg mk (succ_nsmul x.toFinsupp n)
  add_comm x y := congrArg mk (add_comm x.toFinsupp y.toFinsupp)

/-- `R`-module structure on `MalvenutoReutenauer R`. -/
noncomputable instance instModule : Module R (MalvenutoReutenauer R) where
  smul r x := ⟨r • x.toFinsupp⟩
  one_smul x := congrArg mk (one_smul R x.toFinsupp)
  mul_smul r s x := congrArg mk (mul_smul r s x.toFinsupp)
  smul_zero r := congrArg mk (smul_zero r)
  smul_add r x y := congrArg mk (smul_add r x.toFinsupp y.toFinsupp)
  add_smul r s x := congrArg mk (add_smul r s x.toFinsupp)
  zero_smul x := congrArg mk (zero_smul R x.toFinsupp)

@[simp] private lemma toFinsupp_zero : (0 : MalvenutoReutenauer R).toFinsupp = 0 := rfl

@[simp] private lemma toFinsupp_add (x y : MalvenutoReutenauer R) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl

@[simp] private lemma toFinsupp_smul (r : R) (x : MalvenutoReutenauer R) :
    (r • x).toFinsupp = r • x.toFinsupp := rfl

variable (R) in
private def toFinsuppLinearEquiv : MalvenutoReutenauer R ≃ₗ[R] (GradedPerm →₀ R) :=
  { toFun := toFinsupp, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Basis element `[σ]` of degree `n` in `MalvenutoReutenauer R`. -/
noncomputable def of (n : ℕ) (σ : Equiv.Perm (Fin n)) : MalvenutoReutenauer R :=
  ⟨Finsupp.single ⟨n, σ⟩ 1⟩

@[simp] private lemma toFinsupp_of (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (of (R := R) n σ).toFinsupp = Finsupp.single ⟨n, σ⟩ 1 := rfl

/-- Coordinate functional extracting the `(n, σ)`-coefficient of an element of
`MalvenutoReutenauer R`. -/
def coeff (n : ℕ) (σ : Equiv.Perm (Fin n)) : MalvenutoReutenauer R →ₗ[R] R :=
  { toFun := fun x ↦ x.toFinsupp ⟨n, σ⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma coeff_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : MalvenutoReutenauer R) :
    coeff n σ x = x.toFinsupp ⟨n, σ⟩ := rfl

/-- Extensionality for `MalvenutoReutenauer R` via permutation coordinates `coeff n σ`. -/
@[ext] theorem ext {x y : MalvenutoReutenauer R}
    (h : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), coeff n σ x = coeff n σ y) : x = y := by
  cases x; cases y; congr 1; ext ⟨n, σ⟩; exact h n σ

@[simp, grind =] theorem coeff_of_same (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    coeff (R := R) n σ (of n τ) = if σ = τ then 1 else 0 := by
  rw [coeff_apply, toFinsupp_of, Finsupp.single_apply]; by_cases h : σ = τ
  · subst h; simp
  · rw [ite_eq_right_iff.mpr fun heq ↦ (h (eq_of_heq (GradedPerm.mk.inj heq).2)).elim,
      ite_eq_right_iff.mpr fun h' ↦ (h h').elim]

/-- Coordinate of `of n σ` at `(n, σ)` equals `1`. -/
theorem coeff_of_self (n : ℕ) (σ : Equiv.Perm (Fin n)) : coeff (R := R) n σ (of n σ) = 1 := by simp

@[simp, grind =] theorem coeff_of_ne_deg {n m : ℕ} (h : n ≠ m) (σ : Equiv.Perm (Fin n))
    (τ : Equiv.Perm (Fin m)) : coeff (R := R) n σ (of m τ) = 0 := by
  rw [coeff_apply, toFinsupp_of, Finsupp.single_apply]
  exact ite_eq_right_iff.mpr fun heq ↦ (h (congrArg GradedPerm.deg heq)).elim

/-- Transporting `σ : Equiv.Perm (Fin m)` along `finCongr h` preserves `of`. -/
theorem of_permCongr_finCongr {m n : ℕ} (h : m = n) (σ : Equiv.Perm (Fin m)) :
    of (R := R) n ((finCongr h).permCongr σ) = of (R := R) m σ := by subst h; congr 1

/-- Nontriviality of `MalvenutoReutenauer R` over a nontrivial base `R`. -/
instance instNontrivial [Nontrivial R] : Nontrivial (MalvenutoReutenauer R) :=
  ⟨⟨of 0 1, 0, fun h ↦ one_ne_zero (α := R) <| by
    have hc := congrArg (coeff (R := R) 0 1) h; rwa [coeff_of_self, map_zero] at hc⟩⟩

/-- Linear induction principle for `MalvenutoReutenauer R`. -/
@[elab_as_elim] theorem induction_on {motive : MalvenutoReutenauer R → Prop}
    (x : MalvenutoReutenauer R) (zero : motive 0)
    (smul_of : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (r : R), motive (r • of n σ))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  rcases x with ⟨f⟩
  induction f using Finsupp.induction_linear with
  | zero => exact zero
  | add f g hf hg => exact add ⟨f⟩ ⟨g⟩ hf hg
  | single p r =>
    rcases p with ⟨n, σ⟩
    have hsr : (⟨Finsupp.single ⟨n, σ⟩ r⟩ : MalvenutoReutenauer R) = r • of n σ :=
      congrArg mk (by rw [toFinsupp_of, Finsupp.smul_single, smul_eq_mul, mul_one])
    rw [hsr]; exact smul_of n σ r

variable (R) in
private def curryGradedPermEquiv {M : Type v} [AddCommMonoid M] [Module R M] :
    ((n : ℕ) → Equiv.Perm (Fin n) → M) ≃ₗ[R] (GradedPerm → R →ₗ[R] M) where
  toFun f p := (LinearMap.ringLmapEquivSelf R R M).symm (f p.deg p.perm)
  invFun g n σ := LinearMap.ringLmapEquivSelf R R M (g ⟨n, σ⟩)
  left_inv f := by ext n σ; simp
  right_inv g := by ext ⟨n, σ⟩; simp
  map_add' f g := by ext p; simp
  map_smul' r f := by ext p; simp

variable (R) in
/-- Universal property of `MalvenutoReutenauer R` as the free `R`-module on `GradedPerm`. -/
noncomputable def liftLinear {M : Type v} [AddCommMonoid M] [Module R M] :
    ((n : ℕ) → Equiv.Perm (Fin n) → M) ≃ₗ[R] (MalvenutoReutenauer R →ₗ[R] M) :=
  (curryGradedPermEquiv R).trans <| (Finsupp.lsum R).trans <|
    LinearEquiv.arrowCongr (toFinsuppLinearEquiv R).symm (LinearEquiv.refl R M)

@[simp, grind =] theorem liftLinear_of {M : Type v} [AddCommMonoid M] [Module R M]
    (f : (n : ℕ) → Equiv.Perm (Fin n) → M) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    liftLinear R f (of n σ) = f n σ := by
  simp [liftLinear, curryGradedPermEquiv, toFinsuppLinearEquiv, of]

/-- Two `R`-linear maps out of `MalvenutoReutenauer R` are equal if they agree on all `of n σ`. -/
theorem linearMap_ext {M : Type v} [AddCommMonoid M] [Module R M]
    {f g : MalvenutoReutenauer R →ₗ[R] M}
    (h : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)), f (of n σ) = g (of n σ)) : f = g :=
  (liftLinear R).symm.injective (funext fun n ↦ funext fun σ ↦ h n σ)

end Module

section Algebra
variable {R : Type u} [CommSemiring R]

/-- The shifted-shuffle `R`-bilinear multiplication map on `MalvenutoReutenauer R`. -/
noncomputable def mulLinear :
    MalvenutoReutenauer R →ₗ[R] MalvenutoReutenauer R →ₗ[R] MalvenutoReutenauer R :=
  liftLinear R fun p ρ ↦ liftLinear R fun q σ ↦
    ∑ α ∈ shufflesFinset p q, of (p + q) (α * concatPerm ρ σ)

@[simp, grind =] theorem mulLinear_of {p q : ℕ} (ρ : Equiv.Perm (Fin p))
    (σ : Equiv.Perm (Fin q)) : mulLinear (R := R) (of p ρ) (of q σ) =
      ∑ α ∈ shufflesFinset p q, of (p + q) (α * concatPerm ρ σ) := by simp [mulLinear]

private lemma mulLinear_one_left (x : MalvenutoReutenauer R) :
    mulLinear (R := R) (of 0 1) x = x := by
  refine LinearMap.congr_fun
    (linearMap_ext (f := mulLinear (of 0 1)) (g := LinearMap.id) fun q σ ↦ ?_) x
  rw [LinearMap.id_apply, mulLinear_of, shufflesFinset_zero_left, Finset.sum_singleton, one_mul]
  have hcast : (finCongr (Nat.zero_add q)).permCongr
      (concatPerm (1 : Equiv.Perm (Fin 0)) σ) = σ := by
    ext j; simp only [Equiv.permCongr_apply, finCongr_apply, Fin.val_cast]
    have hj : (finCongr (Nat.zero_add q)).symm j = Fin.natAdd 0 j := by ext; simp
    rw [hj, concatPerm_natAdd, Fin.val_natAdd, Nat.zero_add]
  simpa [hcast] using
    (of_permCongr_finCongr (R := R) (Nat.zero_add q) (concatPerm (1 : Equiv.Perm (Fin 0)) σ)).symm

private lemma mulLinear_one_right (x : MalvenutoReutenauer R) :
    mulLinear (R := R) x (of 0 1) = x := by
  refine LinearMap.congr_fun
    (linearMap_ext (f := mulLinear.flip (of 0 1)) (g := LinearMap.id) fun p ρ ↦ ?_) x
  change mulLinear (of p ρ) (of 0 1) = of p ρ
  rw [mulLinear_of, shufflesFinset_zero_right, Finset.sum_singleton, one_mul]; congr 1; ext i
  exact Fin.addCases (fun _ ↦ by rw [concatPerm_castAdd]; rfl) (fun j ↦ Fin.elim0 j) i

private lemma mulLinear_of_assoc {p q r : ℕ} (ρ : Equiv.Perm (Fin p)) (σ : Equiv.Perm (Fin q))
    (τ : Equiv.Perm (Fin r)) :
    mulLinear (R := R) (mulLinear (of p ρ) (of q σ)) (of r τ) =
      mulLinear (of p ρ) (mulLinear (of q σ) (of r τ)) := by
  have hLHS : mulLinear (R := R) (mulLinear (of p ρ) (of q σ)) (of r τ) =
      ∑ w ∈ shufflesThreeFinset p q r, of (p + q + r) (w * concatPerm (concatPerm ρ σ) τ) := by
    rw [mulLinear_of, map_sum, LinearMap.sum_apply]; simp_rw [mulLinear_of]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun ab _ ↦ ab.2 * concatPerm ab.1 1)
      (fun ab hab ↦ mem_shufflesThreeFinset.mpr (isShufflePermThree_left
        (mem_shufflesFinset.mp (Finset.mem_product.mp hab).1)
        (mem_shufflesFinset.mp (Finset.mem_product.mp hab).2)))
      (fun ab₁ hab₁ ab₂ hab₂ hEq ↦ ?_) (fun w hw ↦ ?_)
      (fun ab _ ↦ by congr 1; rw [mul_assoc, ← concatPerm_mul, one_mul])
    · have hinv := congrArg Inv.inv hEq; simp only [mul_inv_rev, concatPerm_inv, inv_one] at hinv
      have h₁ := mem_shufflesFinset.mp (Finset.mem_product.mp hab₁).2
      have h₂ := mem_shufflesFinset.mp (Finset.mem_product.mp hab₂).2
      have hL := congrArg (shuffleSplitLeft (p + q) r) hinv
      have hS := congrArg (shuffleSplitShuffle (p + q) r) hinv
      rw [shuffleSplitLeft_mul_inv _ _ h₁, shuffleSplitLeft_mul_inv _ _ h₂, inv_inj] at hL
      rw [shuffleSplitShuffle_mul_inv _ _ h₁, shuffleSplitShuffle_mul_inv _ _ h₂] at hS
      exact Prod.ext hL hS
    · obtain ⟨α, hα, β, hβ, rfl⟩ := exists_shufThree_left (mem_shufflesThreeFinset.mp hw)
      exact ⟨(α, β), Finset.mem_product.mpr ⟨hα, hβ⟩, rfl⟩
  have hRHS : mulLinear (R := R) (of p ρ) (mulLinear (of q σ) (of r τ)) =
      ∑ w ∈ shufflesThreeFinset p q r, of (p + q + r) (w * concatPerm (concatPerm ρ σ) τ) := by
    let e := finCongr (add_assoc p q r)
    rw [mulLinear_of, map_sum]; simp_rw [mulLinear_of]; rw [← Finset.sum_product']
    refine Finset.sum_bij (fun gd _ ↦ e.symm.permCongr (gd.2 * concatPerm 1 gd.1))
      (fun gd hgd ↦ mem_shufflesThreeFinset.mpr (isShufflePermThree_right
        (mem_shufflesFinset.mp (Finset.mem_product.mp hgd).1)
        (mem_shufflesFinset.mp (Finset.mem_product.mp hgd).2)))
      (fun gd₁ hgd₁ gd₂ hgd₂ hEq ↦ ?_) (fun w hw ↦ ?_) (fun gd _ ↦ ?_)
    · have hinv := congrArg Inv.inv (e.symm.permCongr.injective hEq)
      simp only [mul_inv_rev, concatPerm_inv, inv_one] at hinv
      have h₁ := mem_shufflesFinset.mp (Finset.mem_product.mp hgd₁).2
      have h₂ := mem_shufflesFinset.mp (Finset.mem_product.mp hgd₂).2
      have hR := congrArg (shuffleSplitRight p (q + r)) hinv
      have hS := congrArg (shuffleSplitShuffle p (q + r)) hinv
      rw [shuffleSplitRight_mul_inv _ _ h₁, shuffleSplitRight_mul_inv _ _ h₂, inv_inj] at hR
      rw [shuffleSplitShuffle_mul_inv _ _ h₁, shuffleSplitShuffle_mul_inv _ _ h₂] at hS
      exact Prod.ext hR hS
    · obtain ⟨γ, hγ, δ, hδ, rfl⟩ := exists_shufThree_right (mem_shufflesThreeFinset.mp hw)
      exact ⟨(γ, δ), Finset.mem_product.mpr ⟨hγ, hδ⟩, rfl⟩
    · rw [← of_permCongr_finCongr (add_assoc p q r).symm]; congr 1
      change e.symm.permCongr (gd.2 * concatPerm ρ (gd.1 * concatPerm σ τ)) = _
      rw [show concatPerm ρ (gd.1 * concatPerm σ τ) =
          concatPerm 1 gd.1 * concatPerm ρ (concatPerm σ τ) by
        rw [← concatPerm_mul, one_mul], ← mul_assoc, ← concatPerm_assoc]
      ext x; simp [e]
  exact hLHS.trans hRHS.symm

private lemma mulLinear_assoc (x y z : MalvenutoReutenauer R) :
    mulLinear (mulLinear x y) z = mulLinear x (mulLinear y z) := by
  induction x using induction_on with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
  | smul_of p ρ r₁ =>
    simp only [map_smul, LinearMap.smul_apply]; congr 1
    induction y using induction_on with
    | zero => simp
    | add y₁ y₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
    | smul_of q σ r₂ =>
      simp only [map_smul, LinearMap.smul_apply]; congr 1
      induction z using induction_on with
      | zero => simp
      | add z₁ z₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | smul_of r τ r₃ =>
        simp only [map_smul]
        exact congrArg (r₃ • ·) (mulLinear_of_assoc ρ σ τ)

/-- Shifted-shuffle `Semiring` structure on `MalvenutoReutenauer R`. -/
noncomputable instance instSemiring : Semiring (MalvenutoReutenauer R) where
  __ := instAddCommMonoid
  one := of 0 1
  mul x y := mulLinear x y
  mul_assoc x y z := by exact mulLinear_assoc x y z
  one_mul x := by exact mulLinear_one_left x
  mul_one x := by exact mulLinear_one_right x
  zero_mul x := by change mulLinear 0 x = 0; simp
  mul_zero x := by change mulLinear x 0 = 0; simp
  left_distrib x y z := map_add (mulLinear x) y z
  right_distrib x y z := LinearMap.congr_fun (map_add mulLinear x y) z

/-- The multiplicative identity of `MalvenutoReutenauer R` is `of 0 1`. -/
theorem one_def : (1 : MalvenutoReutenauer R) = of 0 1 := rfl

/-- In degree `0`, `of 0 σ = 1` for the unique permutation `σ : Equiv.Perm (Fin 0)`. -/
theorem of_zero_eq_one (σ : Equiv.Perm (Fin 0)) : of (R := R) 0 σ = 1 := by
  rw [Subsingleton.elim σ 1, one_def]

@[simp, grind =] theorem of_mul_of {p q : ℕ} (ρ : Equiv.Perm (Fin p)) (σ : Equiv.Perm (Fin q)) :
    of (R := R) p ρ * of (R := R) q σ =
      ∑ α ∈ shufflesFinset p q, of (p + q) (α * concatPerm ρ σ) := mulLinear_of ρ σ

/-- `R`-algebra structure on `MalvenutoReutenauer R`. -/
noncomputable instance instAlgebra : Algebra R (MalvenutoReutenauer R) :=
  Algebra.ofModule
    (fun r x y ↦ by change mulLinear (r • x) y = r • mulLinear x y; simp)
    (fun r x y ↦ by change mulLinear x (r • y) = r • mulLinear x y; simp)

@[simp, grind =] theorem algebraMap_apply (r : R) :
    algebraMap R (MalvenutoReutenauer R) r = r • of 0 1 := by
  rw [Algebra.algebraMap_eq_smul_one, one_def]

private lemma coeff_swap_mul_ne [Nontrivial R] :
    coeff (R := R) 3 (concatPerm (1 : Equiv.Perm (Fin 1)) (Equiv.swap (0 : Fin 2) 1))
        (of 1 1 * of 2 (Equiv.swap (0 : Fin 2) 1)) ≠
      coeff (R := R) 3 (concatPerm (1 : Equiv.Perm (Fin 1)) (Equiv.swap (0 : Fin 2) 1))
        (of 2 (Equiv.swap (0 : Fin 2) 1) * of 1 1) := by
  let τ₀ : Equiv.Perm (Fin 3) := concatPerm (1 : Equiv.Perm (Fin 1)) (Equiv.swap (0 : Fin 2) 1)
  have hL : coeff (R := R) 3 τ₀ (of 1 1 * of 2 (Equiv.swap (0 : Fin 2) 1)) = 1 := by
    rw [of_mul_of, map_sum, Finset.sum_eq_single (1 : Equiv.Perm (Fin 3))]
    · change coeff 3 τ₀ (of 3 (1 * τ₀)) = 1; rw [one_mul, coeff_of_self]
    · intro α _ hα1; change coeff 3 τ₀ (of 3 (α * τ₀)) = 0; rw [coeff_of_same]
      exact ite_eq_right_iff.mpr fun hEq ↦ (hα1 (mul_right_cancel (one_mul τ₀ ▸ hEq.symm))).elim
    · exact fun hmem ↦ (hmem (mem_shufflesFinset.mpr (isShufflePerm_one 1 2))).elim
  have hR : coeff (R := R) 3 τ₀ (of 2 (Equiv.swap (0 : Fin 2) 1) * of 1 1) = 0 := by
    rw [of_mul_of, map_sum]; refine Finset.sum_eq_zero fun β hβ ↦ ?_
    change coeff 3 τ₀ (of 3 (β * concatPerm (Equiv.swap (0 : Fin 2) 1) 1)) = 0
    rw [coeff_of_same]; refine ite_eq_right_iff.mpr fun hEq ↦ ?_
    have hlt := (isShufflePerm_iff.mp (mem_shufflesFinset.mp hβ)).1 (show (0 : Fin 2) < 1 by decide)
    have h0 := congrArg (fun f : Equiv.Perm (Fin 3) ↦ f 0) hEq
    have h1 := congrArg (fun f : Equiv.Perm (Fin 3) ↦ f 1) hEq
    have hc0 : concatPerm (Equiv.swap (0 : Fin 2) 1) (1 : Equiv.Perm (Fin 1)) 0 =
        Fin.castAdd 1 1 := by
      simpa using concatPerm_castAdd (Equiv.swap (0 : Fin 2) 1) (1 : Equiv.Perm (Fin 1)) 0
    have hc1 : concatPerm (Equiv.swap (0 : Fin 2) 1) (1 : Equiv.Perm (Fin 1)) 1 =
        Fin.castAdd 1 0 := by
      simpa using concatPerm_castAdd (Equiv.swap (0 : Fin 2) 1) (1 : Equiv.Perm (Fin 1)) 1
    have hτ₀0 : τ₀ 0 = 0 := by
      simpa [τ₀] using concatPerm_castAdd (1 : Equiv.Perm (Fin 1)) (Equiv.swap (0 : Fin 2) 1) 0
    have hτ₀1 : τ₀ 1 = 2 := by
      simpa [τ₀] using concatPerm_natAdd (1 : Equiv.Perm (Fin 1)) (Equiv.swap (0 : Fin 2) 1) 0
    simp only [mul_apply, hc0, hc1, hτ₀0, hτ₀1] at h0 h1
    rw [← h0, ← h1] at hlt
    have hlt_val := Fin.lt_def.mp hlt
    have hv0 : (τ₀ 0).val = 0 := congrArg Fin.val hτ₀0
    have hv1 : (τ₀ 1).val = 2 := congrArg Fin.val hτ₀1
    omega
  rw [hL, hR]; exact one_ne_zero

/-- Over any nontrivial commutative semiring `R`, `MalvenutoReutenauer R` is noncommutative. -/
theorem not_comm_of_nontrivial [Nontrivial R] :
    ∃ x y : MalvenutoReutenauer R, x * y ≠ y * x :=
  ⟨of 1 1, of 2 (Equiv.swap (0 : Fin 2) 1), fun h ↦ coeff_swap_mul_ne (congrArg _ h)⟩

end Algebra

/-! ### 2. Unconcatenation coalgebra, bialgebra, and connected `ℕ`-grading -/

section Bialgebra
variable {R : Type u} [CommSemiring R]

/-- The unconcatenation `R`-linear coproduct map on `MalvenutoReutenauer R`. -/
noncomputable def comulLinear :
    MalvenutoReutenauer R →ₗ[R] MalvenutoReutenauer R ⊗[R] MalvenutoReutenauer R :=
  liftLinear R fun n σ ↦ ∑ ij ∈ (Finset.antidiagonal n).attach,
    let σ' := (finCongr (Finset.mem_antidiagonal.mp ij.property).symm).permCongr σ
    of ij.val.1 (shuffleSplitLeft ij.val.1 ij.val.2 σ') ⊗ₜ[R]
      of ij.val.2 (shuffleSplitRight ij.val.1 ij.val.2 σ')

/-- The degree-`0` `R`-linear counit map on `MalvenutoReutenauer R`. -/
def counitLinear : MalvenutoReutenauer R →ₗ[R] R := coeff 0 1

/-- `CoalgebraStruct` on `MalvenutoReutenauer R` given by `comulLinear` and `counitLinear`. -/
noncomputable instance instCoalgebraStruct : CoalgebraStruct R (MalvenutoReutenauer R) where
  comul := comulLinear
  counit := counitLinear

@[simp, grind =] theorem comul_of (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Coalgebra.comul (R := R) (of (R := R) n σ) = ∑ ij ∈ (Finset.antidiagonal n).attach,
      let σ' := (finCongr (Finset.mem_antidiagonal.mp ij.property).symm).permCongr σ
      of ij.val.1 (shuffleSplitLeft ij.val.1 ij.val.2 σ') ⊗ₜ[R]
        of ij.val.2 (shuffleSplitRight ij.val.1 ij.val.2 σ') := liftLinear_of _ n σ

/-- Range-indexed form $\Delta([\sigma]) = \sum_{i=0}^n [\sigma_i] \otimes [\sigma'_{n-i}]$ of the
Malvenuto--Reutenauer coproduct. -/
theorem comul_of_eq_sum_range (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Coalgebra.comul (R := R) (of (R := R) n σ) = ∑ i ∈ (Finset.range (n + 1)).attach,
      let σ' := (finCongr (Nat.add_sub_of_le
        (Nat.le_of_lt_succ (Finset.mem_range.mp i.property))).symm).permCongr σ
      of i.val (shuffleSplitLeft i.val (n - i.val) σ') ⊗ₜ[R]
        of (n - i.val) (shuffleSplitRight i.val (n - i.val) σ') := by
  rw [comul_of]; refine Finset.sum_bij
    (fun ij _ ↦ ⟨ij.val.1, Finset.mem_range.mpr (by
      have := Finset.mem_antidiagonal.mp ij.property; omega)⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun ij₁ _ ij₂ _ hEq ↦ by
      have h1 : ij₁.val.1 = ij₂.val.1 := congrArg Subtype.val hEq
      have h12 := Finset.mem_antidiagonal.mp ij₁.property
      have h22 := Finset.mem_antidiagonal.mp ij₂.property
      exact Subtype.ext (Prod.ext h1 (by omega)))
    (fun i _ ↦ ⟨⟨(i.val, n - i.val), Finset.mem_antidiagonal.mpr
      (Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp i.property)))⟩,
      Finset.mem_attach _ _, rfl⟩)
    (fun ⟨⟨a, b⟩, hab⟩ _ ↦ by
      have hb : b = n - a := by have := Finset.mem_antidiagonal.mp hab; omega
      subst hb; rfl)

@[simp, grind =] theorem counit_of (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Coalgebra.counit (R := R) (of (R := R) n σ) = if n = 0 then 1 else 0 := by
  change coeff 0 1 (of n σ) = if n = 0 then 1 else 0
  by_cases hn : n = 0
  · subst hn; rw [Subsingleton.elim σ 1, coeff_of_self]; simp
  · rw [coeff_of_ne_deg (Ne.symm hn), ite_eq_right_iff.mpr fun h ↦ (hn h).elim]

private lemma shuffleSplit_assoc (a b c : ℕ) (τ : Equiv.Perm (Fin (a + b + c))) :
    let τ' := (finCongr (add_assoc a b c)).permCongr τ
    shuffleSplitLeft a b (shuffleSplitLeft (a + b) c τ) = shuffleSplitLeft a (b + c) τ' ∧
      shuffleSplitRight a b (shuffleSplitLeft (a + b) c τ) =
        shuffleSplitLeft b c (shuffleSplitRight a (b + c) τ') ∧
      shuffleSplitRight (a + b) c τ =
        shuffleSplitRight b c (shuffleSplitRight a (b + c) τ') := by
  let e := finCongr (add_assoc a b c); let τ' := e.permCongr τ
  let σ₁ := shuffleSplitLeft a (b + c) τ'; let σbc := shuffleSplitRight a (b + c) τ'
  let δ := shuffleSplitShuffle a (b + c) τ'; let σ₂ := shuffleSplitLeft b c σbc
  let σ₃ := shuffleSplitRight b c σbc; let γ := shuffleSplitShuffle b c σbc
  have hτ' : concatPerm σ₁ (concatPerm σ₂ σ₃) * (δ * concatPerm 1 γ)⁻¹ = τ' := by
    rw [mul_inv_rev, concatPerm_inv, inv_one, ← mul_assoc, ← concatPerm_mul, mul_one,
      concatPerm_shuffleSplit_mul_inv b c σbc, concatPerm_shuffleSplit_mul_inv a (b + c) τ']
  have hτ : concatPerm (concatPerm σ₁ σ₂) σ₃ * (e.symm.permCongr (δ * concatPerm 1 γ))⁻¹ = τ := by
    have hτ'1 : concatPerm σ₁ (concatPerm σ₂ σ₃) = τ' * (δ * concatPerm 1 γ) := by
      rw [← hτ', inv_mul_cancel_right]
    refine mul_inv_eq_iff_eq_mul.mpr ?_; ext x
    have hc := congrArg (fun f : Equiv.Perm _ ↦ e.symm (f (e x))) (concatPerm_assoc σ₁ σ₂ σ₃)
    have hx := congrArg (fun f : Equiv.Perm _ ↦ e.symm (f (e x))) hτ'1
    simpa [τ', e, mul_apply] using congrArg Fin.val (hc.trans hx)
  obtain ⟨α, hα, β, hβ, hfac⟩ := exists_shufThree_left (isShufflePermThree_right
    (isShufflePerm_shuffleSplitShuffle b c σbc) (isShufflePerm_shuffleSplitShuffle a (b + c) τ'))
  rw [← hfac, mul_inv_rev, concatPerm_inv, inv_one, ← mul_assoc, ← concatPerm_mul, mul_one] at hτ
  obtain ⟨h₁₂, h₃, _⟩ := eq_shuffleSplit_of_mul_inv hβ hτ
  obtain ⟨h₁, h₂, _⟩ := eq_shuffleSplit_of_mul_inv hα h₁₂
  exact ⟨h₁.symm, h₂.symm, h₃.symm⟩

/-- Coassociative `R`-coalgebra structure on `MalvenutoReutenauer R`. -/
noncomputable instance instCoalgebra : Coalgebra R (MalvenutoReutenauer R) where
  coassoc := by
    refine linearMap_ext fun n τ ↦ ?_
    apply (_root_.TensorProduct.assoc R (MalvenutoReutenauer R) (MalvenutoReutenauer R)
      (MalvenutoReutenauer R)).symm.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    have hL : LinearMap.rTensor (MalvenutoReutenauer R) Coalgebra.comul
          (Coalgebra.comul (of (R := R) n τ)) =
        ∑ s ∈ (Finset.antidiagonal n).attach.sigma
            (fun ij ↦ (Finset.antidiagonal ij.val.1).attach),
          let τ₁ := (finCongr (Finset.mem_antidiagonal.mp s.1.property).symm).permCongr τ
          let τ₂ := (finCongr (Finset.mem_antidiagonal.mp s.2.property).symm).permCongr
            (shuffleSplitLeft s.1.val.1 s.1.val.2 τ₁)
          (of s.2.val.1 (shuffleSplitLeft s.2.val.1 s.2.val.2 τ₂) ⊗ₜ[R]
            of s.2.val.2 (shuffleSplitRight s.2.val.1 s.2.val.2 τ₂)) ⊗ₜ[R]
            of s.1.val.2 (shuffleSplitRight s.1.val.1 s.1.val.2 τ₁) := by
      symm; rw [Finset.sum_sigma, comul_of, map_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      symm; simp [LinearMap.rTensor_tmul, comul_of, _root_.TensorProduct.sum_tmul]
    have hR : (_root_.TensorProduct.assoc R (MalvenutoReutenauer R) (MalvenutoReutenauer R)
          (MalvenutoReutenauer R)).symm (LinearMap.lTensor (MalvenutoReutenauer R) Coalgebra.comul
            (Coalgebra.comul (of (R := R) n τ))) =
        ∑ t ∈ (Finset.antidiagonal n).attach.sigma
            (fun kl ↦ (Finset.antidiagonal kl.val.2).attach),
          let σ₁ := (finCongr (Finset.mem_antidiagonal.mp t.1.property).symm).permCongr τ
          let σ₂ := (finCongr (Finset.mem_antidiagonal.mp t.2.property).symm).permCongr
            (shuffleSplitRight t.1.val.1 t.1.val.2 σ₁)
          (of t.1.val.1 (shuffleSplitLeft t.1.val.1 t.1.val.2 σ₁) ⊗ₜ[R]
            of t.2.val.1 (shuffleSplitLeft t.2.val.1 t.2.val.2 σ₂)) ⊗ₜ[R]
            of t.2.val.2 (shuffleSplitRight t.2.val.1 t.2.val.2 σ₂) := by
      symm; rw [Finset.sum_sigma, comul_of, map_sum, map_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      symm; simp [LinearMap.lTensor_tmul, comul_of, _root_.TensorProduct.tmul_sum, map_sum]
    rw [hL, hR]; refine Finset.sum_bij
      (fun s _ ↦ ⟨⟨(s.2.val.1, s.2.val.2 + s.1.val.2), Finset.mem_antidiagonal.mpr (by
          have := Finset.mem_antidiagonal.mp s.1.property
          have := Finset.mem_antidiagonal.mp s.2.property; omega)⟩,
        ⟨(s.2.val.2, s.1.val.2), Finset.mem_antidiagonal.mpr rfl⟩⟩)
      (fun _ _ ↦ Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩)
      (fun ⟨⟨⟨ab₁, c₁⟩, _⟩, ⟨⟨a₁, b₁⟩, g₁⟩⟩ _ ⟨⟨⟨ab₂, c₂⟩, _⟩, ⟨⟨a₂, b₂⟩, g₂⟩⟩ _ hEq ↦ by
        have ha : a₁ = a₂ := congrArg (fun x ↦ x.1.val.1) hEq
        have hb : b₁ = b₂ := congrArg (fun x ↦ x.2.val.1) hEq
        have hc : c₁ = c₂ := congrArg (fun x ↦ x.2.val.2) hEq
        subst ha; subst hb; subst hc
        have hab : ab₁ = ab₂ :=
          (Finset.mem_antidiagonal.mp g₁).symm.trans (Finset.mem_antidiagonal.mp g₂)
        subst hab; rfl)
      (fun ⟨⟨⟨a, bc⟩, h₁⟩, ⟨⟨b, c⟩, g₁⟩⟩ _ ↦ by
        have hsum1 := Finset.mem_antidiagonal.mp h₁
        have hbc : b + c = bc := Finset.mem_antidiagonal.mp g₁; subst hbc
        exact ⟨⟨⟨(a + b, c), Finset.mem_antidiagonal.mpr (by omega)⟩,
          ⟨(a, b), Finset.mem_antidiagonal.mpr rfl⟩⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, rfl⟩)
      (fun ⟨⟨⟨ab, c⟩, habc⟩, ⟨⟨a, b⟩, hab⟩⟩ _ ↦ by
        have hab' : a + b = ab := Finset.mem_antidiagonal.mp hab; subst hab'; dsimp only
        have hrfl1 : ∀ (m : ℕ) (π : Equiv.Perm (Fin m)),
            (finCongr (rfl : m = m)).permCongr π = π := fun _ _ ↦ by ext; rfl
        rw [hrfl1, hrfl1]
        have hcast : (finCongr (by
              have := Finset.mem_antidiagonal.mp habc; omega : n = a + (b + c))).permCongr τ =
            (finCongr (add_assoc a b c)).permCongr
              ((finCongr (Finset.mem_antidiagonal.mp habc).symm).permCongr τ) := by ext; simp
        rw [hcast]
        obtain ⟨e₁, e₂, e₃⟩ := shuffleSplit_assoc a b c
          ((finCongr (Finset.mem_antidiagonal.mp habc).symm).permCongr τ)
        rw [e₁, e₂, e₃])
  rTensor_counit_comp_comul := by
    refine linearMap_ext fun n σ ↦ ?_
    simp only [LinearMap.comp_apply, comul_of, map_sum, LinearMap.rTensor_tmul,
      _root_.TensorProduct.mk_apply]
    rw [Finset.sum_eq_single ⟨(0, n), Finset.mem_antidiagonal.mpr (Nat.zero_add n)⟩]
    · dsimp only
      rw [counit_of, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, shuffleSplitRight_zero_left]
      have hc : (finCongr (Nat.zero_add n)).permCongr
          ((finCongr (Nat.zero_add n).symm).permCongr σ) = σ := by ext; simp
      rw [hc]
    · rintro ⟨⟨a, b⟩, hab⟩ _ hij
      have hne : a ≠ 0 := by
        rintro rfl; have := Finset.mem_antidiagonal.mp hab
        have hb : b = n := by omega
        subst hb; exact hij rfl
      dsimp only
      rw [counit_of, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, _root_.TensorProduct.zero_tmul]
    · exact fun hmem ↦ (hmem (Finset.mem_attach _ _)).elim
  lTensor_counit_comp_comul := by
    refine linearMap_ext fun n σ ↦ ?_
    simp only [LinearMap.comp_apply, comul_of, map_sum, LinearMap.lTensor_tmul,
      LinearMap.flip_apply, _root_.TensorProduct.mk_apply]
    rw [Finset.sum_eq_single ⟨(n, 0), Finset.mem_antidiagonal.mpr (Nat.add_zero n)⟩]
    · dsimp only
      rw [counit_of, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, shuffleSplitLeft_zero_right]
      have hc : (finCongr (Nat.add_zero n).symm).permCongr σ = σ := by ext; rfl
      rw [hc]
    · rintro ⟨⟨a, b⟩, hab⟩ _ hij
      have hne : b ≠ 0 := by
        rintro rfl; have := Finset.mem_antidiagonal.mp hab
        have ha : a = n := by omega
        subst ha; exact hij rfl
      dsimp only
      rw [counit_of, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, _root_.TensorProduct.tmul_zero]
    · exact fun hmem ↦ (hmem (Finset.mem_attach _ _)).elim

private lemma comul_of_mul_of {p q : ℕ} (ρ : Equiv.Perm (Fin p)) (σ : Equiv.Perm (Fin q)) :
    Coalgebra.comul (R := R) (of (R := R) p ρ * of (R := R) q σ) =
      Coalgebra.comul (R := R) (of (R := R) p ρ) *
        Coalgebra.comul (R := R) (of (R := R) q σ) := by
  have hLHS : Coalgebra.comul (R := R) (of (R := R) p ρ * of (R := R) q σ) =
      ∑ z ∈ shufflesFinset p q ×ˢ (Finset.antidiagonal (p + q)).attach,
        let σ' := (finCongr (Finset.mem_antidiagonal.mp z.2.property).symm).permCongr
          (z.1 * concatPerm ρ σ)
        of z.2.val.1 (shuffleSplitLeft z.2.val.1 z.2.val.2 σ') ⊗ₜ[R]
          of z.2.val.2 (shuffleSplitRight z.2.val.1 z.2.val.2 σ') := by
    rw [of_mul_of, map_sum]; simp_rw [comul_of]; rw [← Finset.sum_product']
  have hRHS : Coalgebra.comul (R := R) (of (R := R) p ρ) *
        Coalgebra.comul (R := R) (of (R := R) q σ) =
      ∑ s ∈ ((Finset.antidiagonal p).attach ×ˢ (Finset.antidiagonal q).attach).sigma
          (fun pq ↦ shufflesFinset pq.1.val.1 pq.2.val.1 ×ˢ
            shufflesFinset pq.1.val.2 pq.2.val.2),
        let ρ' := (finCongr (Finset.mem_antidiagonal.mp s.1.1.property).symm).permCongr ρ
        let σ' := (finCongr (Finset.mem_antidiagonal.mp s.1.2.property).symm).permCongr σ
        of (s.1.1.val.1 + s.1.2.val.1) (s.2.1 * concatPerm
          (shuffleSplitLeft s.1.1.val.1 s.1.1.val.2 ρ')
          (shuffleSplitLeft s.1.2.val.1 s.1.2.val.2 σ')) ⊗ₜ[R]
        of (s.1.1.val.2 + s.1.2.val.2) (s.2.2 * concatPerm
          (shuffleSplitRight s.1.1.val.1 s.1.1.val.2 ρ')
          (shuffleSplitRight s.1.2.val.1 s.1.2.val.2 σ')) := by
    symm; rw [Finset.sum_sigma, comul_of, comul_of, Finset.sum_mul_sum, ← Finset.sum_product']
    refine (Finset.sum_congr rfl fun pq _ ↦ ?_).symm
    simp only [Algebra.TensorProduct.tmul_mul_tmul, of_mul_of, _root_.TensorProduct.sum_tmul]
    simp_rw [_root_.TensorProduct.tmul_sum]; rw [← Finset.sum_product']
  rw [hLHS, hRHS]; symm
  let Φ : ∀ s ∈ ((Finset.antidiagonal p).attach ×ˢ (Finset.antidiagonal q).attach).sigma
        (fun pq ↦ shufflesFinset pq.1.val.1 pq.2.val.1 ×ˢ
          shufflesFinset pq.1.val.2 pq.2.val.2),
      Equiv.Perm (Fin (p + q)) × ↥(Finset.antidiagonal (p + q)) := fun s _ ↦
    (spliceShuffle (Finset.mem_antidiagonal.mp s.1.1.property)
        (Finset.mem_antidiagonal.mp s.1.2.property) s.2.1 s.2.2,
     ⟨(s.1.1.val.1 + s.1.2.val.1, s.1.1.val.2 + s.1.2.val.2), Finset.mem_antidiagonal.mpr (by
        have := Finset.mem_antidiagonal.mp s.1.1.property
        have := Finset.mem_antidiagonal.mp s.1.2.property; omega)⟩)
  refine Finset.sum_bij Φ ?_ ?_ ?_ ?_
  · intro s hs
    have hs₂ := (Finset.mem_sigma.mp hs).2
    exact Finset.mem_product.mpr ⟨mem_shufflesFinset.mpr
      (isShufflePerm_spliceShuffle (Finset.mem_antidiagonal.mp s.1.1.property)
        (Finset.mem_antidiagonal.mp s.1.2.property)
        (mem_shufflesFinset.mp (Finset.mem_product.mp hs₂).1)
        (mem_shufflesFinset.mp (Finset.mem_product.mp hs₂).2)), Finset.mem_attach _ _⟩
  · intro s₁ _ s₂ _ hEq
    rcases s₁ with ⟨⟨p₁₂, q₁₂⟩, α₁, α₂⟩
    rcases s₂ with ⟨⟨p₁₂', q₁₂'⟩, α₁', α₂'⟩
    have hα : spliceShuffle (Finset.mem_antidiagonal.mp p₁₂.property)
        (Finset.mem_antidiagonal.mp q₁₂.property) α₁ α₂ =
      spliceShuffle (Finset.mem_antidiagonal.mp p₁₂'.property)
        (Finset.mem_antidiagonal.mp q₁₂'.property) α₁' α₂' := congrArg Prod.fst hEq
    have ha : p₁₂.val.1 + q₁₂.val.1 = p₁₂'.val.1 + q₁₂'.val.1 :=
      congrArg (fun x ↦ x.2.val.1) hEq
    have hp₁ : p₁₂.val.1 = p₁₂'.val.1 := by
      have hc₁ := card_lt_spliceShuffle (Finset.mem_antidiagonal.mp p₁₂.property)
        (Finset.mem_antidiagonal.mp q₁₂.property) α₁ α₂
      have hc₂ := card_lt_spliceShuffle (Finset.mem_antidiagonal.mp p₁₂'.property)
        (Finset.mem_antidiagonal.mp q₁₂'.property) α₁' α₂'
      rw [hα, ha] at hc₁; exact hc₁.symm.trans hc₂
    have hp_eq : p₁₂ = p₁₂' := by
      rcases p₁₂ with ⟨⟨p₁, p₂⟩, hp⟩; rcases p₁₂' with ⟨⟨p₁', p₂'⟩, hp'⟩
      dsimp at hp₁; subst hp₁
      have := Finset.mem_antidiagonal.mp hp; have := Finset.mem_antidiagonal.mp hp'
      have hp₂ : p₂ = p₂' := by omega
      subst hp₂; rfl
    have hq_eq : q₁₂ = q₁₂' := by
      rcases q₁₂ with ⟨⟨q₁, q₂⟩, hq⟩; rcases q₁₂' with ⟨⟨q₁', q₂'⟩, hq'⟩
      have hq₁ : q₁ = q₁' := by subst hp_eq; dsimp at ha; omega
      subst hq₁; have := Finset.mem_antidiagonal.mp hq; have := Finset.mem_antidiagonal.mp hq'
      have hq₂ : q₂ = q₂' := by omega
      subst hq₂; rfl
    subst hp_eq; subst hq_eq; obtain ⟨rfl, rfl⟩ := spliceShuffle_inj _ _ hα; rfl
  · rintro ⟨α, ⟨⟨a, b⟩, hab_mem⟩⟩ hz
    have hα := mem_shufflesFinset.mp (Finset.mem_product.mp hz).1
    have hab : a + b = p + q := Finset.mem_antidiagonal.mp hab_mem
    let p₁ := (Finset.univ.filter fun i : Fin p ↦ (α (Fin.castAdd q i)).val < a).card
    let q₁ := (Finset.univ.filter fun j : Fin q ↦ (α (Fin.natAdd p j)).val < a).card
    have hp : p₁ + (p - p₁) = p := Nat.add_sub_of_le (by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin p))
        (fun i : Fin p ↦ (α (Fin.castAdd q i)).val < a))
    have hq : q₁ + (q - q₁) = q := Nat.add_sub_of_le (by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin q))
        (fun j : Fin q ↦ (α (Fin.natAdd p j)).val < a))
    have ha : p₁ + q₁ = a := card_filter_castAdd_add_natAdd α (by omega)
    have hb : (p - p₁) + (q - q₁) = b := by omega
    have hL (i : Fin p) : (α (Fin.castAdd q i)).val < p₁ + q₁ ↔ i.val < p₁ := by
      rw [ha]; exact lt_card_filter_of_strictMono
        (fun _ _ h ↦ (isShufflePerm_iff.mp hα).1 h) a i
    have hR (j : Fin q) : (α (Fin.natAdd p j)).val < p₁ + q₁ ↔ j.val < q₁ := by
      rw [ha]; exact lt_card_filter_of_strictMono
        (fun _ _ h ↦ (isShufflePerm_iff.mp hα).2 h) a j
    obtain ⟨α₁, hα₁, α₂, hα₂, hsp⟩ := exists_spliceShuffle_of_threshold hp hq hα hL hR
    refine ⟨⟨(⟨(p₁, p - p₁), Finset.mem_antidiagonal.mpr hp⟩,
        ⟨(q₁, q - q₁), Finset.mem_antidiagonal.mpr hq⟩), (α₁, α₂)⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩,
        Finset.mem_product.mpr ⟨hα₁, hα₂⟩⟩, Prod.ext hsp (Subtype.ext ?_)⟩
    dsimp only; exact Prod.ext ha hb
  · intro s _
    have hsp := shuffleSplit_spliceShuffle (Finset.mem_antidiagonal.mp s.1.1.property)
      (Finset.mem_antidiagonal.mp s.1.2.property) ρ σ s.2.1 s.2.2 (by
        have := Finset.mem_antidiagonal.mp s.1.1.property
        have := Finset.mem_antidiagonal.mp s.1.2.property; omega)
    dsimp only [Φ] at hsp ⊢; rw [hsp.1, hsp.2]

/-- `R`-bialgebra structure on `MalvenutoReutenauer R`. -/
noncomputable instance instBialgebra : Bialgebra R (MalvenutoReutenauer R) :=
  Bialgebra.mk' R (MalvenutoReutenauer R)
    (by rw [one_def, counit_of]; simp)
    (fun {x y} ↦ by
      refine LinearMap.congr_fun (linearMap_ext (f := Coalgebra.counit ∘ₗ mulLinear x)
        (g := LinearMap.mul R R (Coalgebra.counit x) ∘ₗ Coalgebra.counit) fun q σ ↦ ?_) y
      refine LinearMap.congr_fun (linearMap_ext (f := Coalgebra.counit ∘ₗ mulLinear.flip (of q σ))
        (g := (LinearMap.mul R R).flip (Coalgebra.counit (of q σ)) ∘ₗ Coalgebra.counit)
        fun p ρ ↦ ?_) x
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.mul_apply']
      change Coalgebra.counit (of (R := R) p ρ * of (R := R) q σ) =
        Coalgebra.counit (of (R := R) p ρ) * Coalgebra.counit (of (R := R) q σ)
      by_cases hpq : p = 0 ∧ q = 0
      · rcases hpq with ⟨rfl, rfl⟩
        rw [of_zero_eq_one ρ, of_zero_eq_one σ, mul_one, one_def (R := R), counit_of]; simp
      · rw [of_mul_of, map_sum, Finset.sum_eq_zero, counit_of, counit_of]
        · by_cases hp : p = 0 <;> by_cases hq : q = 0 <;> simp_all
        · intro _ _
          rw [counit_of]
          exact ite_eq_right_iff.mpr fun h ↦ (hpq ⟨by omega, by omega⟩).elim)
    (by
      rw [one_def, comul_of, Finset.sum_eq_single ⟨(0, 0), Finset.mem_antidiagonal.mpr rfl⟩]
      · dsimp only; rw [of_zero_eq_one, of_zero_eq_one, ← Algebra.TensorProduct.one_def]
      · rintro ⟨⟨a, b⟩, hab⟩ _ hij
        have := Finset.mem_antidiagonal.mp hab; have ha : a = 0 := by omega
        have hb : b = 0 := by omega
        subst ha; subst hb; exact (hij rfl).elim
      · exact fun hmem ↦ (hmem (Finset.mem_attach _ _)).elim)
    (fun {x y} ↦ by
      let mulT := LinearMap.mul R (MalvenutoReutenauer R ⊗[R] MalvenutoReutenauer R)
      refine LinearMap.congr_fun (linearMap_ext (f := Coalgebra.comul ∘ₗ mulLinear x)
        (g := mulT (Coalgebra.comul x) ∘ₗ Coalgebra.comul) fun q σ ↦ ?_) y
      refine LinearMap.congr_fun (linearMap_ext (f := Coalgebra.comul ∘ₗ mulLinear.flip (of q σ))
        (g := mulT.flip (Coalgebra.comul (of q σ)) ∘ₗ Coalgebra.comul) fun p ρ ↦ ?_) x
      exact comul_of_mul_of ρ σ)

/-- The degree-`1` generator `of 1 1` is primitive in `MalvenutoReutenauer R`. -/
theorem isPrimitiveElem_of_one : Bialgebra.IsPrimitiveElem R (of (R := R) 1 1) := by
  refine ⟨by rw [counit_of]; exact ite_eq_right_iff.mpr (by omega), ?_⟩
  rw [comul_of_eq_sum_range (R := R) 1 1,
    show (Finset.range 2).attach = {⟨0, by decide⟩, ⟨1, by decide⟩} by decide,
    Finset.sum_pair (by decide)]
  dsimp only; rw [of_zero_eq_one, of_zero_eq_one]
  congr 2 <;> exact congrArg (of (R := R) 1) (Subsingleton.elim _ _)

/-- Over any nontrivial commutative semiring `R`, `MalvenutoReutenauer R` is non-cocommutative. -/
theorem not_cocomm_of_nontrivial [Nontrivial R] :
    ∃ x : MalvenutoReutenauer R,
      _root_.TensorProduct.comm R (MalvenutoReutenauer R) (MalvenutoReutenauer R)
        (Coalgebra.comul (R := R) x) ≠ Coalgebra.comul (R := R) x := by
  let τ₀ : Equiv.Perm (Fin 3) := concatPerm (1 : Equiv.Perm (Fin 1)) (Equiv.swap (0 : Fin 2) 1)
  let φ : (MalvenutoReutenauer R ⊗[R] MalvenutoReutenauer R) →ₗ[R] R := _root_.TensorProduct.lift
    (((LinearMap.mul R R).comp (coeff (R := R) 1 1)).compl₂ (coeff 2 (Equiv.swap (0 : Fin 2) 1)))
  refine ⟨of 3 τ₀, fun h ↦ ?_⟩
  have hφ := congrArg φ h
  have hRHS : φ (Coalgebra.comul (of (R := R) 3 τ₀)) = 1 := by
    rw [comul_of, map_sum, Finset.sum_eq_single ⟨(1, 2), Finset.mem_antidiagonal.mpr rfl⟩]
    · dsimp only [φ]
      have hc : (finCongr (rfl : 1 + 2 = 3)).permCongr τ₀ = τ₀ * 1⁻¹ := by simp; rfl
      rw [_root_.TensorProduct.lift.tmul, LinearMap.compl₂_apply, LinearMap.comp_apply,
        LinearMap.mul_apply', hc, shuffleSplitLeft_mul_inv _ _ (isShufflePerm_one 1 2),
        shuffleSplitRight_mul_inv _ _ (isShufflePerm_one 1 2), coeff_of_self, coeff_of_self,
        mul_one]
    · rintro ⟨⟨a, b⟩, hab⟩ _ hij; dsimp only [φ]
      rw [_root_.TensorProduct.lift.tmul, LinearMap.compl₂_apply, LinearMap.comp_apply,
        LinearMap.mul_apply']
      have hne : a ≠ 1 := by
        rintro rfl; have := Finset.mem_antidiagonal.mp hab
        have hb : b = 2 := by omega
        subst hb; exact hij rfl
      rw [coeff_of_ne_deg (Ne.symm hne), zero_mul]
    · exact fun hmem ↦ (hmem (Finset.mem_attach _ _)).elim
  have hLHS : φ (_root_.TensorProduct.comm R _ _ (Coalgebra.comul (of (R := R) 3 τ₀))) = 0 := by
    rw [comul_of, map_sum, map_sum]; refine Finset.sum_eq_zero fun ⟨⟨a, b⟩, hab⟩ _ ↦ ?_
    dsimp only [φ]
    rw [_root_.TensorProduct.comm_tmul, _root_.TensorProduct.lift.tmul, LinearMap.compl₂_apply,
      LinearMap.comp_apply, LinearMap.mul_apply']
    by_cases hb : b = 1
    · subst hb; have ha : a = 2 := by have := Finset.mem_antidiagonal.mp hab; omega
      subst ha; have hcast : (finCongr (rfl : 2 + 1 = 3)).permCongr τ₀ = τ₀ := by ext; rfl
      rw [hcast, coeff_of_same 2, ite_eq_right_iff.mpr, mul_zero]
      intro hEq; have hmul := concatPerm_shuffleSplit 2 1 τ₀; rw [← hEq] at hmul
      have hlt := (isShufflePerm_iff.mp (isShufflePerm_shuffleSplitShuffle 2 1 τ₀)).1
        (show (0 : Fin 2) < 1 by decide)
      have h0 := congrArg (fun f : Equiv.Perm (Fin 3) ↦ f 0) hmul
      have h1 := congrArg (fun f : Equiv.Perm (Fin 3) ↦ f 1) hmul
      have hc0 : concatPerm (Equiv.swap (0 : Fin 2) 1) (shuffleSplitRight 2 1 τ₀) 0 = 1 := by
        simpa using concatPerm_castAdd (Equiv.swap (0 : Fin 2) 1) (shuffleSplitRight 2 1 τ₀) 0
      have hc1 : concatPerm (Equiv.swap (0 : Fin 2) 1) (shuffleSplitRight 2 1 τ₀) 1 = 0 := by
        simpa using concatPerm_castAdd (Equiv.swap (0 : Fin 2) 1) (shuffleSplitRight 2 1 τ₀) 1
      have hτ₀2 : (1 : Fin 3) = τ₀ 2 := by
        symm; simpa [τ₀] using concatPerm_natAdd (1 : Equiv.Perm (Fin 1))
          (Equiv.swap (0 : Fin 2) 1) 1
      have hτ₀0 : (0 : Fin 3) = τ₀ 0 := by
        symm; simpa [τ₀] using concatPerm_castAdd (1 : Equiv.Perm (Fin 1))
          (Equiv.swap (0 : Fin 2) 1) 0
      simp only [hc0, hc1, mul_apply] at h0 h1
      have hw0 := τ₀.injective (h0.symm.trans hτ₀2)
      have hw1 := τ₀.injective (h1.symm.trans hτ₀0)
      rw [show Fin.castAdd 1 (0 : Fin 2) = 0 from rfl,
        show Fin.castAdd 1 (1 : Fin 2) = 1 from rfl, hw0, hw1] at hlt
      exact absurd hlt (by decide)
    · rw [coeff_of_ne_deg (Ne.symm hb), zero_mul]
  rw [hLHS, hRHS] at hφ; exact zero_ne_one hφ

variable (R) in
/-- Homogeneous submodule of degree `n` in `MalvenutoReutenauer R`, consisting of linear
combinations of permutations in `Equiv.Perm (Fin n)`. -/
def homogeneousSubmodule (n : ℕ) : Submodule R (MalvenutoReutenauer R) where
  carrier := {x | ∀ (m : ℕ) (σ : Equiv.Perm (Fin m)), m ≠ n → coeff m σ x = 0}
  zero_mem' _ _ _ := map_zero _
  add_mem' hx hy m σ hm := by rw [map_add, hx m σ hm, hy m σ hm, add_zero]
  smul_mem' r x hx m σ hm := by rw [map_smul, hx m σ hm, smul_eq_mul, mul_zero]

@[simp, grind =] theorem mem_homogeneousSubmodule {n : ℕ} {x : MalvenutoReutenauer R} :
    x ∈ homogeneousSubmodule R n ↔
      ∀ (m : ℕ) (σ : Equiv.Perm (Fin m)), m ≠ n → coeff m σ x = 0 := Iff.rfl

/-- Every basis element `of n σ` belongs to `homogeneousSubmodule R n`. -/
theorem of_mem_homogeneousSubmodule (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    of (R := R) n σ ∈ homogeneousSubmodule R n := fun _ _ hm ↦ coeff_of_ne_deg hm _ _

private lemma eq_sum_of_mem_homogeneousSubmodule {n : ℕ} {x : MalvenutoReutenauer R}
    (hx : x ∈ homogeneousSubmodule R n) :
    x = ∑ σ : Equiv.Perm (Fin n), coeff n σ x • of n σ := by
  ext m τ; rw [map_sum]; by_cases hm : m = n
  · subst hm; rw [Finset.sum_eq_single τ]
    · rw [map_smul, coeff_of_self, smul_eq_mul, mul_one]
    · intro σ _ hστ
      rw [map_smul, coeff_of_same, ite_eq_right_iff.mpr fun h ↦ (hστ h.symm).elim,
        smul_eq_mul, mul_zero]
    · exact fun hmem ↦ (hmem (Finset.mem_univ τ)).elim
  · rw [hx m τ hm, Finset.sum_eq_zero]; intro σ _
    rw [map_smul, coeff_of_ne_deg hm, smul_eq_mul, mul_zero]

/-- Multiplicative `ℕ`-grading on `MalvenutoReutenauer R` by `homogeneousSubmodule R`. -/
instance instGradedMonoid : SetLike.GradedMonoid (homogeneousSubmodule R) where
  one_mem := of_mem_homogeneousSubmodule 0 1
  mul_mem {i j x y} hx hy := by
    rw [eq_sum_of_mem_homogeneousSubmodule hx, eq_sum_of_mem_homogeneousSubmodule hy,
      Finset.sum_mul]
    refine Submodule.sum_mem _ fun ρ _ ↦ ?_
    rw [Finset.mul_sum]; refine Submodule.sum_mem _ fun σ _ ↦ ?_
    rw [smul_mul_smul_comm, of_mul_of]
    exact Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun _ _ ↦ of_mem_homogeneousSubmodule (i + j) _)

/-- Canonical `R`-linear homogeneous decomposition map for `MalvenutoReutenauer R`. -/
noncomputable def decomposeLinear :
    MalvenutoReutenauer R →ₗ[R] DirectSum ℕ fun n ↦ ↥(homogeneousSubmodule R n) :=
  liftLinear R fun n σ ↦ DirectSum.lof R ℕ (fun i ↦ ↥(homogeneousSubmodule R i)) n
    ⟨of n σ, of_mem_homogeneousSubmodule n σ⟩

/-- Internal `ℕ`-graded `R`-algebra structure on `MalvenutoReutenauer R`. -/
noncomputable instance instGradedAlgebra : GradedAlgebra (homogeneousSubmodule R) where
  __ := instGradedMonoid
  decompose' := decomposeLinear
  left_inv x := LinearMap.congr_fun
    (linearMap_ext (f := DirectSum.coeLinearMap (homogeneousSubmodule R) ∘ₗ decomposeLinear)
      (g := LinearMap.id) fun n σ ↦ by simp [decomposeLinear]) x
  right_inv d := LinearMap.congr_fun
    (DirectSum.linearMap_ext R (ψ := decomposeLinear ∘ₗ
        DirectSum.coeLinearMap (homogeneousSubmodule R)) (ψ' := LinearMap.id) fun n ↦
      LinearMap.ext fun u ↦ by
        have hu : u = ∑ σ : Equiv.Perm (Fin n),
            coeff n σ u.val • ⟨of n σ, of_mem_homogeneousSubmodule n σ⟩ :=
          Subtype.ext (by
            rw [Submodule.coe_sum]
            simpa using eq_sum_of_mem_homogeneousSubmodule u.property)
        rw [hu, map_sum, map_sum]
        exact Finset.sum_congr rfl fun σ _ ↦ by simp [decomposeLinear, ← LinearMap.map_smul]) d

end Bialgebra

/-! ### 3. Ring structure, connected graded bialgebra, and Takeuchi Hopf algebra -/

section HopfAlgebra
variable {R : Type u} [CommRing R]

/-- Additive commutative group structure on `MalvenutoReutenauer R` over a commutative ring `R`. -/
noncomputable instance instAddCommGroup : AddCommGroup (MalvenutoReutenauer R) where
  __ := instAddCommMonoid
  neg x := ⟨-x.toFinsupp⟩
  sub x y := ⟨x.toFinsupp - y.toFinsupp⟩
  zsmul z x := ⟨z • x.toFinsupp⟩
  sub_eq_add_neg x y := congrArg mk (sub_eq_add_neg x.toFinsupp y.toFinsupp)
  zsmul_zero' x := congrArg mk (zero_zsmul x.toFinsupp)
  zsmul_succ' n x := congrArg mk (SubNegMonoid.zsmul_succ' n x.toFinsupp)
  zsmul_neg' n x := congrArg mk (SubNegMonoid.zsmul_neg' n x.toFinsupp)
  neg_add_cancel x := congrArg mk (neg_add_cancel x.toFinsupp)

/-- Shifted-shuffle `Ring` structure on `MalvenutoReutenauer R` over a commutative ring `R`. -/
noncomputable instance instRing : Ring (MalvenutoReutenauer R) where
  __ := instSemiring
  __ := instAddCommGroup

/-- `MalvenutoReutenauer R` is a connected `ℕ`-graded `R`-bialgebra under
`homogeneousSubmodule R`. -/
instance instIsConnectedGraded : Bialgebra.IsConnectedGraded R (homogeneousSubmodule R) where
  grade_zero_le_range x hx := ⟨coeff 0 1 x, by
    have hsum := eq_sum_of_mem_homogeneousSubmodule hx
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
      ext σ; simp [Subsingleton.elim σ 1]
    rw [huniv, Finset.sum_singleton] at hsum; simpa using hsum.symm⟩
  counit_eq_zero_of_mem_pos _ hn _ hx := hx 0 1 (by omega)
  comul_mem_antidiagonal _ _ hx := by
    rw [eq_sum_of_mem_homogeneousSubmodule hx, map_sum]
    refine Submodule.sum_mem _ fun _ _ ↦ ?_
    rw [map_smul, comul_of]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun ij _ ↦ ?_)
    refine le_iff_mem_imp_mem.mp (Finset.single_le_sum (f := fun kl : ℕ × ℕ ↦
      LinearMap.range (_root_.TensorProduct.map (homogeneousSubmodule R kl.1).subtype
        (homogeneousSubmodule R kl.2).subtype)) (fun _ _ ↦ bot_le) ij.property)
      ⟨⟨_, of_mem_homogeneousSubmodule ij.val.1 _⟩ ⊗ₜ[R]
        ⟨_, of_mem_homogeneousSubmodule ij.val.2 _⟩, rfl⟩

/-- `MalvenutoReutenauer R` is Takeuchi conilpotent over any commutative ring `R`. -/
instance instIsTakeuchiConilpotent :
    Bialgebra.IsTakeuchiConilpotent R (MalvenutoReutenauer R) :=
  Bialgebra.IsConnectedGraded.isTakeuchiConilpotent (homogeneousSubmodule R)

/-- Connected graded Takeuchi `HopfAlgebra` structure on `MalvenutoReutenauer R`. -/
noncomputable instance instHopfAlgebra : HopfAlgebra R (MalvenutoReutenauer R) :=
  Bialgebra.hopfAlgebraOfConnectedGraded (homogeneousSubmodule R)

@[grind =] theorem antipode_of_one :
    HopfAlgebra.antipode R (of (R := R) 1 1) = -of (R := R) 1 1 :=
  Bialgebra.takeuchiAntipode_of_mem_one (ℬ := homogeneousSubmodule R)
    (of_mem_homogeneousSubmodule 1 1)

@[simp, grind =] theorem takeuchiAntipode_of_one :
    Bialgebra.takeuchiAntipode R (MalvenutoReutenauer R) (of (R := R) 1 1) = -of (R := R) 1 1 :=
  antipode_of_one

end HopfAlgebra
end MalvenutoReutenauer
end Equiv.Perm
