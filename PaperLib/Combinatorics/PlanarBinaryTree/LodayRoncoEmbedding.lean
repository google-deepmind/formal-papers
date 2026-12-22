module

public import PaperLib.Combinatorics.PlanarBinaryTree.LodayRonco
public import PaperLib.Combinatorics.PlanarBinaryTree.MalvenutoReutenauer
public import PaperLib.Combinatorics.PlanarBinaryTree.TreeFiber
public import Mathlib.RingTheory.Bialgebra.Hom

import TauCeti.Algebra.HopfAlgebra.Basic

/-!
# Embedding of the Loday--Ronco Hopf Algebra into the Malvenuto--Reutenauer Hopf Algebra

Constructs the canonical injective bialgebra (and over a commutative ring, Hopf algebra)
homomorphism `BinaryTree.LodayRonco.toMalvenutoReutenauer R` from `BinaryTree.LodayRonco R` into
`Equiv.Perm.MalvenutoReutenauer R` (Loday and Ronco, *Adv. Math.* **139** (1998), 293--309) over
any commutative (semi)ring `R` under standard Lean axioms.

## Main declarations

- Linear map & injectivity: `toMalvenutoReutenauerLinear*`, `coeff_toMalvenutoReutenauerLinear*`,
  `toMalvenutoReutenauerLinear_injective`.
- Bialgebra compatibilities: `toMalvenutoReutenauerLinear_{mul,one}`,
  `comul_toMalvenutoReutenauerLinear*`, `counit_toMalvenutoReutenauerLinear`.
- Bundled embedding, evaluations & antipode: `toMalvenutoReutenauer*`,
  `coeff_toMalvenutoReutenauer`, `toMalvenutoReutenauer_of_corolla*`,
  `treeFiber_corolla_node_corolla`, `toMalvenutoReutenauer_antipode*`.

## Source correspondence (`LodayRoncoEmbedding.tex`, )

- `toMalvenutoReutenauerLinear`, `_def`, `_of`.
- `coeff_toMalvenutoReutenauerLinear*`, `*_injective`.
- `*_toMalvenutoReutenauerLinear*`, `toMalvenutoReutenauer*`
  (`_toLinearMap`, `_apply`, `_of`, `_injective`, `coeff_*`, `_one`, `_mul`, `_comul`, `_counit`).
- `toMalvenutoReutenauer_of_corolla*`,
  `treeFiber_corolla_node_corolla`, `toMalvenutoReutenauer_antipode*`.

## References

* João N. Esteves, *A Quantization of the Loday-Ronco Hopf Algebra*, arXiv:2109.09680 (2021)
  (source licensed under CC BY 4.0).
-/

public section

universe u

namespace BinaryTree.LodayRonco

open Equiv.Perm
open scoped BinaryTree TensorProduct

/-! ### 1. Underlying linear map, coordinate formula, and injectivity -/

section Linear
variable {R : Type u} [CommSemiring R]

variable (R) in
/-- The `R`-linear fiber-sum map `LodayRonco R →ₗ[R] MalvenutoReutenauer R` sending `[t]` to
`∑ σ ∈ treeFiber t, [σ]`. -/
noncomputable def toMalvenutoReutenauerLinear : LodayRonco R →ₗ[R] MalvenutoReutenauer R :=
  liftLinear R fun t ↦ ∑ σ ∈ treeFiber t, MalvenutoReutenauer.of t.numNodes σ

/-- Definitional expansion of `BinaryTree.LodayRonco.toMalvenutoReutenauerLinear`. -/
theorem toMalvenutoReutenauerLinear_def :
    toMalvenutoReutenauerLinear R =
      liftLinear R fun t ↦ ∑ σ ∈ treeFiber t, MalvenutoReutenauer.of t.numNodes σ := by rfl

/-- Evaluation of `toMalvenutoReutenauerLinear R` on a basis tree `of t`. -/
@[simp, grind =]
theorem toMalvenutoReutenauerLinear_of (t : BinaryTree Unit) :
    toMalvenutoReutenauerLinear R (of t) =
      ∑ σ ∈ treeFiber t, MalvenutoReutenauer.of t.numNodes σ := liftLinear_of _ t

/-- Coordinate of `toMalvenutoReutenauerLinear R (of t)` at `(n, τ)` equals `1` if
`τ.permToTree = t` and `0` otherwise. -/
@[grind =]
theorem coeff_toMalvenutoReutenauerLinear_of (n : ℕ) (τ : Equiv.Perm (Fin n))
    (t : BinaryTree Unit) :
    MalvenutoReutenauer.coeff (R := R) n τ (toMalvenutoReutenauerLinear R (of t)) =
      if τ.permToTree = t then 1 else 0 := by
  rw [toMalvenutoReutenauerLinear_of, map_sum]; by_cases hn : n = t.numNodes
  · subst hn; by_cases hτ : τ.permToTree = t
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hτ).elim, Finset.sum_eq_single τ]
      · exact MalvenutoReutenauer.coeff_of_self _ τ
      · exact fun σ _ hne ↦ by rw [MalvenutoReutenauer.coeff_of_same,
          ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim]
      · exact fun hmem ↦ (hmem (mem_treeFiber.mpr hτ)).elim
    · rw [ite_eq_right_iff.mpr fun h ↦ (hτ h).elim, Finset.sum_eq_zero]
      exact fun σ hσ ↦ by rw [MalvenutoReutenauer.coeff_of_same, ite_eq_right_iff]; exact
        fun h ↦ (hτ (h ▸ mem_treeFiber.mp hσ)).elim
  · rw [ite_eq_right_iff.mpr fun (h : τ.permToTree = t) ↦
        (hn (h ▸ numNodes_permToTree τ).symm).elim, Finset.sum_eq_zero]
    exact fun σ _ ↦ MalvenutoReutenauer.coeff_of_ne_deg hn τ σ

/-- Coordinate of `toMalvenutoReutenauerLinear R x` at `(n, τ)` equals the `τ.permToTree`
coordinate of `x` in `LodayRonco R`. -/
theorem coeff_toMalvenutoReutenauerLinear (n : ℕ) (τ : Equiv.Perm (Fin n)) (x : LodayRonco R) :
    MalvenutoReutenauer.coeff (R := R) n τ (toMalvenutoReutenauerLinear R x) =
      LodayRonco.coeff (R := R) τ.permToTree x := by
  induction x using induction_on with
  | zero => simp
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | smul_of t _ =>
    simp only [map_smul, smul_eq_mul, coeff_toMalvenutoReutenauerLinear_of, LodayRonco.coeff_of]
    congr 1; by_cases h : τ.permToTree = t <;> simp [h, Ne.symm]

/-- Over any commutative semiring `R`, `toMalvenutoReutenauerLinear R` is injective. -/
theorem toMalvenutoReutenauerLinear_injective :
    Function.Injective (toMalvenutoReutenauerLinear (R := R)) := by
  intro x y hxy; ext t; obtain ⟨τ, hτ⟩ := Equiv.Perm.permToTree_surjective t
  have hc := congrArg (MalvenutoReutenauer.coeff (R := R) t.numNodes τ) hxy
  rwa [coeff_toMalvenutoReutenauerLinear, coeff_toMalvenutoReutenauerLinear, hτ] at hc

end Linear

/-! ### 2. Multiplicativity, comultiplicativity, and counit compatibility -/

section BialgHom
variable {R : Type u} [CommSemiring R]

private lemma permCongr_finCongr_val {m n : ℕ} (h : m = n) (σ : Equiv.Perm (Fin m)) (x : Fin n) :
    ((finCongr h).permCongr σ x).val = (σ ((finCongr h).symm x)).val := rfl

private lemma finCongr_symm_eq {m n : ℕ} (h : m = n) (x : Fin n) (y : Fin m)
    (hy : x.val = y.val) : (finCongr h).symm x = y := Fin.ext hy

private lemma finCongr_permCongr_apply_val {m n : ℕ} (h : m = n) (σ : Equiv.Perm (Fin m))
    (x : Fin n) (y : Fin m) (hy : x.val = y.val) :
    ((finCongr h).permCongr σ x).val = (σ y).val := by
  rw [permCongr_finCongr_val, finCongr_symm_eq h x y hy]

private lemma permCongr_finCongr_insertMaxAt {m n : ℕ} (h : m = n) (p : Fin (m + 1))
    (π : Equiv.Perm (Fin m)) :
    (finCongr (congrArg (· + 1) h)).permCongr (insertMaxAt p π) =
      insertMaxAt (finCongr (congrArg (· + 1) h) p) ((finCongr h).permCongr π) := by
  subst h; exact congrArg (insertMaxAt p) (by ext; simp)

private noncomputable def graftMR :
    MalvenutoReutenauer R →ₗ[R] MalvenutoReutenauer R →ₗ[R] MalvenutoReutenauer R :=
  MalvenutoReutenauer.liftLinear R fun p ρ ↦ MalvenutoReutenauer.liftLinear R fun q τ ↦
    ∑ w ∈ shufflesFinset p q, MalvenutoReutenauer.of (p + q + 1)
      (insertMaxAt ⟨p, Nat.lt_succ_of_le (Nat.le_add_right p q)⟩ (w * concatPerm ρ τ))

@[simp] private lemma graftMR_of {p q : ℕ} (ρ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) :
    graftMR (R := R) (MalvenutoReutenauer.of p ρ) (MalvenutoReutenauer.of q τ) =
      ∑ w ∈ shufflesFinset p q, MalvenutoReutenauer.of (p + q + 1)
        (insertMaxAt ⟨p, Nat.lt_succ_of_le (Nat.le_add_right p q)⟩ (w * concatPerm ρ τ)) := by
  simp [graftMR]

private lemma toMalvenutoReutenauerLinear_graftLin (x y : LodayRonco R) :
    toMalvenutoReutenauerLinear R (graftLin x y) =
      graftMR (toMalvenutoReutenauerLinear R x) (toMalvenutoReutenauerLinear R y) := by
  have heq : (LinearMap.llcomp R (LodayRonco R) (LodayRonco R) (MalvenutoReutenauer R)
      (toMalvenutoReutenauerLinear R)).comp graftLin =
      (graftMR.comp (toMalvenutoReutenauerLinear R)).compl₂ (toMalvenutoReutenauerLinear R) :=
    linearMap_ext₂ fun l r ↦ by
      change toMalvenutoReutenauerLinear R (graftLin (of l) (of r)) =
        graftMR (toMalvenutoReutenauerLinear R (of l)) (toMalvenutoReutenauerLinear R (of r))
      rw [graftLin_of, toMalvenutoReutenauerLinear_of, toMalvenutoReutenauerLinear_of,
        toMalvenutoReutenauerLinear_of, sum_treeFiber_node]
      simp only [map_sum, LinearMap.sum_apply, graftMR_of]; rw [Finset.sum_comm]; rfl
  exact LinearMap.congr_fun (LinearMap.congr_fun heq x) y

private lemma sum_shufflesThreeFinset_left {M : Type*} [AddCommMonoid M] (p q r : ℕ)
    (f : Equiv.Perm (Fin (p + q + r)) → M) :
    ∑ α ∈ shufflesFinset p q, ∑ β ∈ shufflesFinset (p + q) r, f (β * concatPerm α 1) =
      ∑ w ∈ shufflesThreeFinset p q r, f w := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun ab _ ↦ ab.2 * concatPerm ab.1 1)
    (fun _ h ↦ mem_shufflesThreeFinset.mpr (isShufflePermThree_left
      (mem_shufflesFinset.mp (Finset.mem_product.mp h).1)
      (mem_shufflesFinset.mp (Finset.mem_product.mp h).2))) (fun ab₁ h₁ ab₂ h₂ hEq ↦ ?_)
    (fun _ hw ↦ let ⟨α, hα, β, hβ, h⟩ := exists_shufThree_left (mem_shufflesThreeFinset.mp hw)
      ⟨(α, β), Finset.mem_product.mpr ⟨hα, hβ⟩, h⟩) (fun _ _ ↦ rfl)
  have hinv := congrArg Inv.inv hEq; simp only [mul_inv_rev, concatPerm_inv, inv_one] at hinv
  have s₁ := mem_shufflesFinset.mp (Finset.mem_product.mp h₁).2
  have s₂ := mem_shufflesFinset.mp (Finset.mem_product.mp h₂).2
  exact Prod.ext
    (by
      simpa [shuffleSplitLeft_mul_inv _ _ s₁, shuffleSplitLeft_mul_inv _ _ s₂] using
        congrArg (shuffleSplitLeft (p + q) r) hinv)
    (by
      simpa [shuffleSplitShuffle_mul_inv _ _ s₁, shuffleSplitShuffle_mul_inv _ _ s₂] using
        congrArg (shuffleSplitShuffle (p + q) r) hinv)

private lemma sum_shufflesThreeFinset_right {M : Type*} [AddCommMonoid M] (p q r : ℕ)
    (f : Equiv.Perm (Fin (p + q + r)) → M) :
    ∑ γ ∈ shufflesFinset q r, ∑ δ ∈ shufflesFinset p (q + r),
        f ((finCongr (add_assoc p q r)).symm.permCongr (δ * concatPerm 1 γ)) =
      ∑ w ∈ shufflesThreeFinset p q r, f w := by
  let e := finCongr (add_assoc p q r); rw [← Finset.sum_product']
  refine Finset.sum_bij (fun gd _ ↦ e.symm.permCongr (gd.2 * concatPerm 1 gd.1))
    (fun _ h ↦ mem_shufflesThreeFinset.mpr (isShufflePermThree_right
      (mem_shufflesFinset.mp (Finset.mem_product.mp h).1)
      (mem_shufflesFinset.mp (Finset.mem_product.mp h).2))) (fun gd₁ h₁ gd₂ h₂ hEq ↦ ?_)
    (fun _ hw ↦ let ⟨γ, hγ, δ, hδ, h⟩ := exists_shufThree_right (mem_shufflesThreeFinset.mp hw)
      ⟨(γ, δ), Finset.mem_product.mpr ⟨hγ, hδ⟩, h⟩) (fun _ _ ↦ rfl)
  have hinv := congrArg Inv.inv (e.symm.permCongr.injective hEq)
  simp only [mul_inv_rev, concatPerm_inv, inv_one] at hinv
  have s₁ := mem_shufflesFinset.mp (Finset.mem_product.mp h₁).2
  have s₂ := mem_shufflesFinset.mp (Finset.mem_product.mp h₂).2
  exact Prod.ext
    (by
      simpa [shuffleSplitRight_mul_inv _ _ s₁, shuffleSplitRight_mul_inv _ _ s₂] using
        congrArg (shuffleSplitRight p (q + r)) hinv)
    (by
      simpa [shuffleSplitShuffle_mul_inv _ _ s₁, shuffleSplitShuffle_mul_inv _ _ s₂] using
        congrArg (shuffleSplitShuffle p (q + r)) hinv)

private lemma sum_shuffles_partition {M : Type*} [AddCommMonoid M] (a b c d : ℕ)
    (f : Equiv.Perm (Fin ((a + b + 1) + (c + d + 1))) → M) :
    ∑ α ∈ shufflesFinset (a + b + 1) (c + d + 1), f α =
      (∑ α ∈ (shufflesFinset (a + b + 1) (c + d + 1)).filter (fun α ↦ α (Fin.castAdd (c + d + 1)
          (Fin.last (a + b))) = Fin.last (a + b + 1 + (c + d))), f α) +
      (∑ α ∈ (shufflesFinset (a + b + 1) (c + d + 1)).filter (fun α ↦ α (Fin.natAdd (a + b + 1)
          (Fin.last (c + d))) = Fin.last (a + b + 1 + (c + d))), f α) := by
  let S₁ := (shufflesFinset (a + b + 1) (c + d + 1)).filter fun α ↦
    α (Fin.castAdd (c + d + 1) (Fin.last (a + b))) = Fin.last (a + b + 1 + (c + d))
  let S₂ := (shufflesFinset (a + b + 1) (c + d + 1)).filter fun α ↦
    α (Fin.natAdd (a + b + 1) (Fin.last (c + d))) = Fin.last (a + b + 1 + (c + d))
  have hunion : S₁ ∪ S₂ = shufflesFinset (a + b + 1) (c + d + 1) := by
    ext α; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hα ↦ ?_⟩
    have hs := isShufflePerm_iff.mp (mem_shufflesFinset.mp hα)
    refine Fin.addCases (m := a + b + 1) (n := c + d + 1)
      (fun i hi ↦ Or.inl ⟨hα, (eq_or_lt_of_le (Fin.le_last i)).elim (fun h ↦ h ▸ hi) fun hlt ↦
        absurd (hi ▸ hs.1 hlt) (not_lt_of_ge (Fin.le_last _))⟩)
      (fun j hj ↦ Or.inr ⟨hα, (eq_or_lt_of_le (Fin.le_last j)).elim (fun h ↦ h ▸ hj) fun hlt ↦
        absurd (hj ▸ hs.2 hlt) (not_lt_of_ge (Fin.le_last _))⟩)
      (α⁻¹ (Fin.last (a + b + 1 + (c + d)))) (α.apply_symm_apply _)
  have hdisj : _root_.Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun α h₁ h₂ ↦ by
    have hv := congrArg Fin.val (α.injective
      ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm))
    simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_last] at hv; omega
  change _ = ∑ α ∈ S₁, f α + ∑ α ∈ S₂, f α; rw [← Finset.sum_union hdisj, hunion]

private lemma sum_shuffles_leftMax_bij {M : Type*} [AddCommMonoid M] (a b c d : ℕ)
    (f : Equiv.Perm (Fin ((a + b + 1) + (c + d + 1))) → M) :
    ∑ α ∈ (shufflesFinset (a + b + 1) (c + d + 1)).filter (fun α ↦ α (Fin.castAdd (c + d + 1)
          (Fin.last (a + b))) = Fin.last (a + b + 1 + (c + d))), f α =
      ∑ γ ∈ shufflesFinset (a + b) (c + d + 1),
        f (insertMaxAt (m := a + b + 1 + (c + d)) ⟨a + b, by omega⟩
          ((finCongr (by omega : (a + b) + (c + d + 1) = a + b + 1 + (c + d))).permCongr γ)) := by
  let pos : Fin ((a + b + 1 + (c + d)) + 1) := ⟨a + b, by omega⟩
  have hmid : (a + b) + (c + d + 1) = a + b + 1 + (c + d) := by omega
  let e := finCongr hmid; symm
  refine Finset.sum_bij (fun γ _ ↦ insertMaxAt (m := a + b + 1 + (c + d)) pos (e.permCongr γ))
    (fun γ hγ ↦ Finset.mem_filter.mpr ⟨mem_shufflesFinset.mpr ?_,
      by rw [show Fin.castAdd (c + d + 1) (Fin.last (a + b)) = pos from rfl,
        insertMaxAt_apply_self]⟩)
    (fun _ _ _ _ h ↦ e.permCongr.injective (insertMaxAt_inj_right.mp h)) (fun α hα ↦ ?_)
    (fun _ _ ↦ rfl)
  · have hγ' := isShufflePerm_iff.mp (mem_shufflesFinset.mp hγ)
    refine isShufflePerm_iff.mpr ⟨fun i₁ i₂ hi ↦ ?_, fun j₁ j₂ hj ↦ ?_⟩
    · rw [insertMaxAt_apply_of_lt pos _ (Fin.lt_def.mpr (by simp [pos]; omega))]
      rcases eq_or_lt_of_le (Fin.le_last i₂) with rfl | h2
      · rw [show Fin.castAdd (c + d + 1) (Fin.last (a + b)) = pos from rfl,
          insertMaxAt_apply_self]; exact Fin.castSucc_lt_last _
      · rw [insertMaxAt_apply_of_lt pos _ (Fin.lt_def.mpr (by simpa [pos] using Fin.lt_def.mp h2)),
          Fin.castSucc_lt_castSucc_iff, Fin.lt_def,
          finCongr_permCongr_apply_val hmid γ _ (Fin.castAdd (c + d + 1) ⟨i₁.val, by omega⟩) rfl,
          finCongr_permCongr_apply_val hmid γ _ (Fin.castAdd (c + d + 1) ⟨i₂.val, by omega⟩) rfl]
        exact Fin.lt_def.mp (hγ'.1 (show (⟨i₁.val, by omega⟩ : Fin (a + b)) <
          ⟨i₂.val, by omega⟩ from hi))
    · rw [insertMaxAt_apply_of_gt pos _ (Fin.lt_def.mpr (by simp [pos]; omega)),
        insertMaxAt_apply_of_gt pos _ (Fin.lt_def.mpr (by simp [pos]; omega)),
        Fin.castSucc_lt_castSucc_iff, Fin.lt_def,
        finCongr_permCongr_apply_val hmid γ _ (Fin.natAdd (a + b) j₁) (by simp),
        finCongr_permCongr_apply_val hmid γ _ (Fin.natAdd (a + b) j₂) (by simp)]
      exact Fin.lt_def.mp (hγ'.2 hj)
  · obtain ⟨hα, hpos⟩ := Finset.mem_filter.mp hα
    have hpos' : α pos = Fin.last (a + b + 1 + (c + d)) := hpos
    have hα' := isShufflePerm_iff.mp (mem_shufflesFinset.mp hα)
    let γ := (finCongr hmid.symm).permCongr (removeMaxAt α)
    have hval (x) : (γ x).val = (α (pos.succAbove (e x))).val := by
      rw [finCongr_permCongr_apply_val hmid.symm _ x (e x) rfl, ← Fin.val_castSucc,
        castSucc_removeMaxAt_eq α hpos']
    refine ⟨γ, mem_shufflesFinset.mpr (isShufflePerm_iff.mpr ⟨fun i₁ i₂ hi ↦ ?_,
        fun j₁ j₂ hj ↦ ?_⟩), by rw [show e.permCongr γ = removeMaxAt α by ext x; simp [γ, e],
      ← α.symm_apply_eq.mpr hpos'.symm]; exact insertMaxAt_removeMaxAt α⟩
    · have hs (i : Fin (a + b)) : pos.succAbove (e (Fin.castAdd (c + d + 1) i)) =
          Fin.castAdd (c + d + 1) i.castSucc :=
        Fin.ext (by rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp [e, pos]))]; rfl)
      rw [Fin.lt_def, hval, hval, hs, hs]; exact Fin.lt_def.mp (hα'.1 hi)
    · have hs (j : Fin (c + d + 1)) : pos.succAbove (e (Fin.natAdd (a + b) j)) =
          Fin.natAdd (a + b + 1) j := Fin.ext (by
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp [e, pos]))]; simp [e]; omega)
      rw [Fin.lt_def, hval, hval, hs, hs]; exact Fin.lt_def.mp (hα'.2 hj)

private lemma sum_shuffles_rightMax_bij {M : Type*} [AddCommMonoid M] (a b c d : ℕ)
    (f : Equiv.Perm (Fin ((a + b + 1) + (c + d + 1))) → M) :
    ∑ α ∈ (shufflesFinset (a + b + 1) (c + d + 1)).filter (fun α ↦ α (Fin.natAdd (a + b + 1)
          (Fin.last (c + d))) = Fin.last (a + b + 1 + (c + d))), f α =
      ∑ β ∈ shufflesFinset (a + b + 1) (c + d),
        f (insertMaxAt (m := a + b + 1 + (c + d)) (Fin.last (a + b + 1 + (c + d))) β) := by
  let lastP : Fin ((a + b + 1 + (c + d)) + 1) := Fin.last (a + b + 1 + (c + d)); symm
  have hlastP : Fin.natAdd (a + b + 1) (Fin.last (c + d)) = lastP := Fin.ext (by simp [lastP])
  refine Finset.sum_bij (fun β _ ↦ insertMaxAt (m := a + b + 1 + (c + d)) lastP β)
    (fun β hβ ↦ Finset.mem_filter.mpr ⟨mem_shufflesFinset.mpr ?_,
      by rw [hlastP, insertMaxAt_apply_self]⟩)
    (fun _ _ _ _ h ↦ insertMaxAt_inj_right.mp h) (fun α hα ↦ ?_) (fun _ _ ↦ rfl)
  · have hβ' := isShufflePerm_iff.mp (mem_shufflesFinset.mp hβ)
    refine isShufflePerm_iff.mpr ⟨fun i₁ i₂ hi ↦ ?_, fun j₁ j₂ hj ↦ ?_⟩
    · rw [insertMaxAt_apply_of_lt lastP _ (Fin.lt_def.mpr (by simp [lastP]; omega)),
        insertMaxAt_apply_of_lt lastP _ (Fin.lt_def.mpr (by simp [lastP]; omega)),
        Fin.castSucc_lt_castSucc_iff]; exact hβ'.1 hi
    · rw [insertMaxAt_apply_of_lt lastP _ (Fin.lt_def.mpr (by simp [lastP]; omega))]
      rcases eq_or_lt_of_le (Fin.le_last j₂) with rfl | h2
      · rw [hlastP, insertMaxAt_apply_self]; exact Fin.castSucc_lt_last _
      · rw [insertMaxAt_apply_of_lt lastP _ (Fin.lt_def.mpr (by simp [lastP]; omega)),
          Fin.castSucc_lt_castSucc_iff]
        exact hβ'.2 (show (⟨j₁.val, by omega⟩ : Fin (c + d)) < ⟨j₂.val, by omega⟩ from hj)
  · obtain ⟨hα, hlast⟩ := Finset.mem_filter.mp hα
    have hα' := isShufflePerm_iff.mp (mem_shufflesFinset.mp hα)
    have hpos : α lastP = Fin.last (a + b + 1 + (c + d)) := hlastP ▸ hlast
    refine ⟨removeMaxAt α, mem_shufflesFinset.mpr (isShufflePerm_iff.mpr ⟨fun i₁ i₂ hi ↦ ?_,
        fun j₁ j₂ hj ↦ ?_⟩),
      by rw [← α.symm_apply_eq.mpr hpos.symm]; exact insertMaxAt_removeMaxAt α⟩
    · have hs (i : Fin (a + b + 1)) : lastP.succAbove (Fin.castAdd (c + d) i) =
          Fin.castAdd (c + d + 1) i := Fin.ext (by
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp [lastP]; omega))]; rfl)
      rw [← Fin.castSucc_lt_castSucc_iff, castSucc_removeMaxAt_eq α hpos,
        castSucc_removeMaxAt_eq α hpos, hs, hs]; exact hα'.1 hi
    · have hs (j : Fin (c + d)) : lastP.succAbove (Fin.natAdd (a + b + 1) j) =
          Fin.natAdd (a + b + 1) j.castSucc := Fin.ext (by
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp [lastP]))]; rfl)
      rw [← Fin.castSucc_lt_castSucc_iff, castSucc_removeMaxAt_eq α hpos,
        castSucc_removeMaxAt_eq α hpos, hs, hs]; exact hα'.2 hj

private lemma insertMaxAt_mul_concatPerm_left (a b c d : ℕ)
    (γ : Equiv.Perm (Fin ((a + b) + (c + d + 1)))) (π₁ : Equiv.Perm (Fin (a + b)))
    (σ₂ : Equiv.Perm (Fin (c + d + 1))) (hmid : (a + b) + (c + d + 1) = a + b + 1 + (c + d)) :
    insertMaxAt (m := a + b + 1 + (c + d)) ⟨a + b, by omega⟩ ((finCongr hmid).permCongr γ) *
        concatPerm (insertMaxAt ⟨a, by omega⟩ π₁) σ₂ =
      insertMaxAt (m := a + b + 1 + (c + d)) ⟨a, by omega⟩
        ((finCongr hmid).permCongr (γ * concatPerm π₁ σ₂)) := by
  let p₀ : Fin (a + b + 1) := ⟨a, by omega⟩
  let p₁ : Fin (a + b + 1 + (c + d) + 1) := ⟨a + b, by omega⟩
  let p₂ : Fin (a + b + 1 + (c + d) + 1) := ⟨a, by omega⟩
  refine Equiv.ext (Fin.addCases (m := a + b + 1) (n := c + d + 1) (fun i ↦ ?_) (fun j ↦ ?_))
  · rw [Equiv.Perm.mul_apply, concatPerm_castAdd]
    rcases eq_or_ne i p₀ with rfl | hne
    · rw [insertMaxAt_apply_self, show Fin.castAdd (c + d + 1) (Fin.last (a + b)) = p₁ from rfl,
        insertMaxAt_apply_self, show Fin.castAdd (c + d + 1) p₀ = p₂ from rfl,
        insertMaxAt_apply_self]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
      have hsucc : Fin.castAdd (c + d + 1) (p₀.succAbove k) =
          p₂.succAbove ((finCongr hmid) (Fin.castAdd (c + d + 1) k)) := by
        ext; by_cases hk : k.val < a <;> simp [Fin.succAbove, p₀, p₂, Fin.lt_def, hk]
      rw [insertMaxAt_apply_succAbove, hsucc, insertMaxAt_apply_succAbove,
        insertMaxAt_apply_of_lt p₁ _ (Fin.lt_def.mpr (by simp [p₁]))]
      apply Fin.ext; simp only [Fin.val_castSucc, permCongr_finCongr_val, Equiv.Perm.mul_apply]
      congr 2; conv_rhs => rw [Equiv.symm_apply_apply, concatPerm_castAdd]
      exact finCongr_symm_eq hmid _ _ rfl
  · have hsucc : Fin.natAdd (a + b + 1) j =
        p₂.succAbove ((finCongr hmid) (Fin.natAdd (a + b) j)) := by
      ext; rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp [p₂]; omega))]; simp; omega
    rw [Equiv.Perm.mul_apply, concatPerm_natAdd, hsucc, insertMaxAt_apply_succAbove,
      insertMaxAt_apply_of_gt p₁ _ (Fin.lt_def.mpr (by simp [p₁]; omega))]
    apply Fin.ext; simp only [Fin.val_castSucc, permCongr_finCongr_val, Equiv.Perm.mul_apply]
    congr 2; conv_rhs => rw [Equiv.symm_apply_apply, concatPerm_natAdd]
    exact Fin.ext (by simp)

private lemma insertMaxAt_mul_concatPerm_right (a b c d : ℕ)
    (β : Equiv.Perm (Fin ((a + b + 1) + (c + d))))
    (σ₁ : Equiv.Perm (Fin (a + b + 1))) (π₂ : Equiv.Perm (Fin (c + d))) :
    insertMaxAt (m := a + b + 1 + (c + d)) (Fin.last (a + b + 1 + (c + d))) β *
        concatPerm σ₁ (insertMaxAt ⟨c, by omega⟩ π₂) =
      insertMaxAt (m := a + b + 1 + (c + d)) ⟨(a + b + 1) + c, by omega⟩
        (β * concatPerm σ₁ π₂) := by
  let p₀ : Fin (c + d + 1) := ⟨c, by omega⟩
  let p₁ : Fin (a + b + 1 + (c + d) + 1) := Fin.last (a + b + 1 + (c + d))
  let p₂ : Fin (a + b + 1 + (c + d) + 1) := ⟨(a + b + 1) + c, by omega⟩
  refine Equiv.ext (Fin.addCases (m := a + b + 1) (n := c + d + 1) (fun i ↦ ?_) (fun j ↦ ?_))
  · have hsucc : Fin.castAdd (c + d + 1) i = p₂.succAbove (Fin.castAdd (c + d) i) := by
      ext; rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp [p₂]; omega))]; rfl
    rw [Equiv.Perm.mul_apply, concatPerm_castAdd, hsucc, insertMaxAt_apply_succAbove,
      insertMaxAt_apply_of_lt p₁ _ (Fin.lt_def.mpr
        (by simpa [p₁] using Nat.lt_of_lt_of_le (σ₁ i).isLt (Nat.le_add_right _ _)))]
    apply Fin.ext; simp only [Fin.val_castSucc, Equiv.Perm.mul_apply]; congr 2
    rw [show (⟨(Fin.castAdd (c + d + 1) (σ₁ i)).val, by simp; omega⟩ :
        Fin ((a + b + 1) + (c + d))) = Fin.castAdd (c + d) (σ₁ i) from Fin.ext rfl,
      concatPerm_castAdd]
  · rw [Equiv.Perm.mul_apply, concatPerm_natAdd]
    rcases eq_or_ne j p₀ with rfl | hne
    · rw [insertMaxAt_apply_self, show Fin.natAdd (a + b + 1) (Fin.last (c + d)) = p₁ from
        Fin.ext (by simp [p₁]), insertMaxAt_apply_self,
        show Fin.natAdd (a + b + 1) p₀ = p₂ from rfl, insertMaxAt_apply_self]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
      have hsucc : Fin.natAdd (a + b + 1) (p₀.succAbove k) =
          p₂.succAbove (Fin.natAdd (a + b + 1) k) := by
        ext; by_cases hk : k.val < c <;> simp [Fin.succAbove, p₀, p₂, Fin.lt_def, hk]; omega
      rw [insertMaxAt_apply_succAbove, hsucc, insertMaxAt_apply_succAbove,
        insertMaxAt_apply_of_lt p₁ _ (Fin.lt_def.mpr (by simp [p₁]))]
      apply Fin.ext; simp only [Fin.val_castSucc, Equiv.Perm.mul_apply]; congr 2
      rw [concatPerm_natAdd]; exact Fin.ext (by simp)

private lemma numNodes_node_eq (l r : BinaryTree Unit) :
    (l △ r).numNodes = l.numNodes + r.numNodes + 1 := rfl

private lemma toMR_of_node_eq (l r : BinaryTree Unit) :
    toMalvenutoReutenauerLinear R (of (l △ r)) =
      ∑ σ ∈ treeFiber (l △ r), MalvenutoReutenauer.of (l.numNodes + r.numNodes + 1)
        ((finCongr (numNodes_node_eq l r)).permCongr σ) := by
  rw [toMalvenutoReutenauerLinear_of]
  exact Finset.sum_congr rfl fun σ _ ↦ (MalvenutoReutenauer.of_permCongr_finCongr _ σ).symm

private lemma graftMR_sum_left {α : Type*} (s : Finset α) (f : α → MalvenutoReutenauer R)
    (y : MalvenutoReutenauer R) : graftMR (∑ a ∈ s, f a) y = ∑ a ∈ s, graftMR (f a) y := by
  rw [map_sum, LinearMap.sum_apply]

private lemma sum_treeFiber_node_finCongr {M : Type*} [AddCommMonoid M] (l r : BinaryTree Unit)
    (f : Equiv.Perm (Fin (l.numNodes + r.numNodes + 1)) → M) :
    ∑ σ ∈ treeFiber (l △ r), f ((finCongr (numNodes_node_eq l r)).permCongr σ) =
      ∑ ρ ∈ treeFiber l, ∑ τ ∈ treeFiber r, ∑ w ∈ shufflesFinset l.numNodes r.numNodes,
        f (insertMaxAt ⟨l.numNodes, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩
          (w * concatPerm ρ τ)) := by
  rw [sum_treeFiber_node]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ congrArg f (Equiv.ext fun _ ↦ Fin.ext rfl)

private lemma mul_node_right_sum {a b c d : ℕ} (σ₁ : Equiv.Perm (Fin (a + b + 1)))
    (ρ₂ : Equiv.Perm (Fin c)) (τ₂ : Equiv.Perm (Fin d)) :
    ∑ u₁ ∈ shufflesFinset (a + b + 1) c, ∑ v₁ ∈ shufflesFinset ((a + b + 1) + c) d,
        MalvenutoReutenauer.of (R := R) (((a + b + 1) + c) + d + 1)
          (insertMaxAt ⟨(a + b + 1) + c, by omega⟩ (v₁ * concatPerm (u₁ * concatPerm σ₁ ρ₂) τ₂)) =
      ∑ w₂ ∈ shufflesFinset c d, ∑ α ∈ (shufflesFinset (a + b + 1) (c + d + 1)).filter
          (fun α ↦ α (Fin.natAdd (a + b + 1) (Fin.last (c + d))) =
            Fin.last (a + b + 1 + (c + d))),
        MalvenutoReutenauer.of (R := R) ((a + b + 1) + (c + d + 1))
          (α * concatPerm σ₁ (insertMaxAt ⟨c, by omega⟩ (w₂ * concatPerm ρ₂ τ₂))) := by
  simp_rw [sum_shuffles_rightMax_bij a b c d]
  have hL (u₁ v₁) : insertMaxAt ⟨(a + b + 1) + c, by omega⟩
      (v₁ * concatPerm (u₁ * concatPerm σ₁ ρ₂) τ₂) =
      insertMaxAt ⟨(a + b + 1) + c, by omega⟩
        ((v₁ * concatPerm u₁ 1) * concatPerm (concatPerm σ₁ ρ₂) τ₂) := by
    congr 1; rw [mul_assoc]; conv_lhs => arg 2; rw [← one_mul τ₂, concatPerm_mul]
  simp_rw [hL, sum_shufflesThreeFinset_left (M := MalvenutoReutenauer R) (a + b + 1) c d
    (fun y ↦ MalvenutoReutenauer.of (((a + b + 1) + c) + d + 1)
      (insertMaxAt ⟨(a + b + 1) + c, by omega⟩ (y * concatPerm (concatPerm σ₁ ρ₂) τ₂))),
    ← sum_shufflesThreeFinset_right]
  refine Finset.sum_congr rfl fun w₂ _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [insertMaxAt_mul_concatPerm_right a b c d β σ₁ (w₂ * concatPerm ρ₂ τ₂),
    ← MalvenutoReutenauer.of_permCongr_finCongr (congrArg (· + 1) (add_assoc (a + b + 1) c d))]
  congr 1; rw [permCongr_finCongr_insertMaxAt (add_assoc (a + b + 1) c d)]; congr 1
  rw [Equiv.permCongr_mul, show (finCongr (add_assoc (a + b + 1) c d)).permCongr
      ((finCongr (add_assoc (a + b + 1) c d)).symm.permCongr (β * concatPerm 1 w₂)) =
      β * concatPerm 1 w₂ by ext z; simp,
    concatPerm_assoc, mul_assoc, ← concatPerm_mul, one_mul]

private lemma mul_node_left_sum {a b c d : ℕ} (ρ₁ : Equiv.Perm (Fin a)) (τ₁ : Equiv.Perm (Fin b))
    (σ₂ : Equiv.Perm (Fin (c + d + 1))) :
    ∑ w₁ ∈ shufflesFinset a b, ∑ α ∈ (shufflesFinset (a + b + 1) (c + d + 1)).filter
          (fun α ↦ α (Fin.castAdd (c + d + 1) (Fin.last (a + b))) =
            Fin.last (a + b + 1 + (c + d))),
        MalvenutoReutenauer.of (R := R) ((a + b + 1) + (c + d + 1))
          (α * concatPerm (insertMaxAt ⟨a, by omega⟩ (w₁ * concatPerm ρ₁ τ₁)) σ₂) =
      ∑ γ₀ ∈ shufflesFinset b (c + d + 1), ∑ δ ∈ shufflesFinset a (b + (c + d + 1)),
        MalvenutoReutenauer.of (R := R) (a + (b + (c + d + 1)) + 1)
          (insertMaxAt ⟨a, by omega⟩ (δ * concatPerm ρ₁ (γ₀ * concatPerm τ₁ σ₂))) := by
  symm; simp_rw [sum_shuffles_leftMax_bij a b c d]
  have hdeg : a + (b + (c + d + 1)) = a + b + 1 + (c + d) := by omega
  have hmid : (a + b) + (c + d + 1) = a + b + 1 + (c + d) := by omega
  have hR (w₁ γ) : MalvenutoReutenauer.of (R := R) ((a + b + 1) + (c + d + 1))
        (insertMaxAt (m := a + b + 1 + (c + d)) ⟨a + b, by omega⟩ ((finCongr hmid).permCongr γ) *
          concatPerm (insertMaxAt ⟨a, by omega⟩ (w₁ * concatPerm ρ₁ τ₁)) σ₂) =
      MalvenutoReutenauer.of ((a + b + 1) + (c + d + 1))
        (insertMaxAt (m := a + b + 1 + (c + d)) ⟨a, by omega⟩ ((finCongr hmid).permCongr
          ((γ * concatPerm w₁ 1) * concatPerm (concatPerm ρ₁ τ₁) σ₂))) := by
    rw [insertMaxAt_mul_concatPerm_left a b c d γ (w₁ * concatPerm ρ₁ τ₁) σ₂ hmid]
    congr 3; rw [mul_assoc]; conv_lhs => arg 2; rw [← one_mul σ₂, concatPerm_mul]
  simp_rw [hR, sum_shufflesThreeFinset_left (M := MalvenutoReutenauer R) a b (c + d + 1)
    (fun y ↦ MalvenutoReutenauer.of ((a + b + 1) + (c + d + 1))
      (insertMaxAt (m := a + b + 1 + (c + d)) ⟨a, by omega⟩ ((finCongr hmid).permCongr
        (y * concatPerm (concatPerm ρ₁ τ₁) σ₂)))), ← sum_shufflesThreeFinset_right]
  refine Finset.sum_congr rfl fun γ₀ _ ↦ Finset.sum_congr rfl fun δ _ ↦ ?_
  let e₁ := finCongr (add_assoc a b (c + d + 1))
  rw [← MalvenutoReutenauer.of_permCongr_finCongr (congrArg (· + 1) hdeg)]
  congr 1; rw [permCongr_finCongr_insertMaxAt hdeg]; congr 1
  rw [show (finCongr hdeg).permCongr (δ * concatPerm ρ₁ (γ₀ * concatPerm τ₁ σ₂)) =
      (finCongr hmid).permCongr (e₁.symm.permCongr
        (δ * concatPerm ρ₁ (γ₀ * concatPerm τ₁ σ₂))) by ext z; simp [e₁]]
  congr 1; conv_lhs => arg 2; rw [← one_mul ρ₁, concatPerm_mul]
  rw [Equiv.permCongr_mul, Equiv.permCongr_mul, ← mul_assoc, ← Equiv.permCongr_mul,
    show e₁.symm.permCongr (concatPerm ρ₁ (concatPerm τ₁ σ₂)) =
      concatPerm (concatPerm ρ₁ τ₁) σ₂ by rw [← concatPerm_assoc]; ext z; simp [e₁]]

private lemma toMalvenutoReutenauerLinear_mul_node (l₁ r₁ l₂ r₂ : BinaryTree Unit)
    (ih1 : toMalvenutoReutenauerLinear R (of (l₁ △ r₁) * of l₂) =
      toMalvenutoReutenauerLinear R (of (l₁ △ r₁)) * toMalvenutoReutenauerLinear R (of l₂))
    (ih2 : toMalvenutoReutenauerLinear R (of r₁ * of (l₂ △ r₂)) =
      toMalvenutoReutenauerLinear R (of r₁) * toMalvenutoReutenauerLinear R (of (l₂ △ r₂))) :
    toMalvenutoReutenauerLinear R (of (l₁ △ r₁) * of (l₂ △ r₂)) =
      toMalvenutoReutenauerLinear R (of (l₁ △ r₁)) *
        toMalvenutoReutenauerLinear R (of (l₂ △ r₂)) := by
  rw [of_mul_of, mulTree_node_node, map_add, toMalvenutoReutenauerLinear_graftLin,
    toMalvenutoReutenauerLinear_graftLin, ← of_mul_of, ← of_mul_of, ih1, ih2]
  conv_rhs =>
    rw [toMR_of_node_eq l₁ r₁, toMR_of_node_eq l₂ r₂, Finset.sum_mul]
    simp only [Finset.mul_sum, MalvenutoReutenauer.of_mul_of,
      sum_shuffles_partition l₁.numNodes r₁.numNodes l₂.numNodes r₂.numNodes,
      Finset.sum_add_distrib]; rw [add_comm]
  congr 1
  · rw [toMR_of_node_eq l₁ r₁, toMalvenutoReutenauerLinear_of l₂,
      toMalvenutoReutenauerLinear_of r₂, Finset.sum_mul]
    simp_rw [Finset.mul_sum, MalvenutoReutenauer.of_mul_of, graftMR_sum_left, map_sum, graftMR_of]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ ?_
    rw [sum_treeFiber_node_finCongr l₂ r₂ (fun y ↦ ∑ α ∈ (shufflesFinset
        (l₁.numNodes + r₁.numNodes + 1) (l₂.numNodes + r₂.numNodes + 1)).filter (fun α ↦ α
          (Fin.natAdd (l₁.numNodes + r₁.numNodes + 1) (Fin.last (l₂.numNodes + r₂.numNodes))) =
          Fin.last (l₁.numNodes + r₁.numNodes + 1 + (l₂.numNodes + r₂.numNodes))),
      MalvenutoReutenauer.of _ (α * concatPerm ((finCongr (numNodes_node_eq l₁ r₁)).permCongr σ₁)
        y))]
    refine Finset.sum_congr rfl fun ρ₂ _ ↦ ?_
    rw [Finset.sum_comm (s := shufflesFinset (l₁.numNodes + r₁.numNodes + 1) l₂.numNodes)]
    exact Finset.sum_congr rfl fun τ₂ _ ↦
      mul_node_right_sum ((finCongr (numNodes_node_eq l₁ r₁)).permCongr σ₁) ρ₂ τ₂
  · rw [toMalvenutoReutenauerLinear_of l₁, toMalvenutoReutenauerLinear_of r₁,
      toMR_of_node_eq l₂ r₂, Finset.sum_mul]
    simp_rw [Finset.mul_sum, MalvenutoReutenauer.of_mul_of, graftMR_sum_left, map_sum, graftMR_of]
    rw [sum_treeFiber_node_finCongr l₁ r₁ (fun x ↦ ∑ σ₂ ∈ treeFiber (l₂ △ r₂), ∑ α ∈
      (shufflesFinset (l₁.numNodes + r₁.numNodes + 1) (l₂.numNodes + r₂.numNodes + 1)).filter
        (fun α ↦ α (Fin.castAdd (l₂.numNodes + r₂.numNodes + 1)
            (Fin.last (l₁.numNodes + r₁.numNodes))) =
          Fin.last (l₁.numNodes + r₁.numNodes + 1 + (l₂.numNodes + r₂.numNodes))),
      MalvenutoReutenauer.of _ (α * concatPerm x ((finCongr (numNodes_node_eq l₂ r₂)).permCongr
        σ₂)))]
    refine Finset.sum_congr rfl fun ρ₁ _ ↦ Finset.sum_congr rfl fun τ₁ _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ₂ _ ↦
      (mul_node_left_sum ρ₁ τ₁ ((finCongr (numNodes_node_eq l₂ r₂)).permCongr σ₂)).symm

/-- Unitality of `toMalvenutoReutenauerLinear R`. -/
theorem toMalvenutoReutenauerLinear_one : toMalvenutoReutenauerLinear R (1 : LodayRonco R) = 1 := by
  rw [one_def, toMalvenutoReutenauerLinear_of, treeFiber_nil, Finset.sum_singleton,
    show (BinaryTree.nil : BinaryTree Unit).numNodes = 0 from rfl, MalvenutoReutenauer.one_def]

private lemma toMalvenutoReutenauerLinear_mul_tree : ∀ (n : ℕ) (t₁ t₂ : BinaryTree Unit),
    t₁.numNodes + t₂.numNodes ≤ n →
    toMalvenutoReutenauerLinear R (of t₁ * of t₂) =
      toMalvenutoReutenauerLinear R (of t₁) * toMalvenutoReutenauerLinear R (of t₂) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t₁ t₂ hn; cases t₁ using BinaryTree.unitRecOn with
    | base => rw [of_nil_mul, of_nil_eq_one, toMalvenutoReutenauerLinear_one, one_mul]
    | ind l₁ r₁ => cases t₂ using BinaryTree.unitRecOn with
      | base => rw [mul_of_nil, of_nil_eq_one, toMalvenutoReutenauerLinear_one, mul_one]
      | ind l₂ r₂ =>
        exact toMalvenutoReutenauerLinear_mul_node l₁ r₁ l₂ r₂
          (ih _ (by simp only [BinaryTree.numNodes] at hn ⊢; omega) (l₁ △ r₁) l₂ le_rfl)
          (ih _ (by simp only [BinaryTree.numNodes] at hn ⊢; omega) r₁ (l₂ △ r₂) le_rfl)

/-- Multiplicativity of `toMalvenutoReutenauerLinear R`. -/
theorem toMalvenutoReutenauerLinear_mul (x y : LodayRonco R) :
    toMalvenutoReutenauerLinear R (x * y) =
      toMalvenutoReutenauerLinear R x * toMalvenutoReutenauerLinear R y := by
  induction x using induction_on with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]
  | smul_of t₁ _ =>
    simp only [smul_mul_assoc, map_smul]; congr 1
    induction y using induction_on with
    | zero => simp
    | add _ _ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
    | smul_of t₂ _ =>
      simp only [mul_smul_comm, map_smul]; congr 1
      exact toMalvenutoReutenauerLinear_mul_tree (t₁.numNodes + t₂.numNodes) t₁ t₂ le_rfl

/-! ### 3. Comultiplicativity and counit compatibility -/

private noncomputable def graftTensorMR :
    (MalvenutoReutenauer R ⊗[R] MalvenutoReutenauer R) →ₗ[R]
      (MalvenutoReutenauer R ⊗[R] MalvenutoReutenauer R) →ₗ[R]
        (MalvenutoReutenauer R ⊗[R] MalvenutoReutenauer R) :=
  _root_.TensorProduct.lift
    { toFun := fun u₁ ↦
        { toFun := fun u₂ ↦
            _root_.TensorProduct.map (LinearMap.mul R (MalvenutoReutenauer R) u₁) (graftMR u₂)
          map_add' := fun _ _ ↦ by ext; simp [_root_.TensorProduct.tmul_add]
          map_smul' := fun _ _ ↦ by ext; simp [_root_.TensorProduct.tmul_smul] }
      map_add' := fun _ _ ↦ by ext; simp [_root_.TensorProduct.add_tmul]
      map_smul' := fun _ _ ↦ by ext; simp [_root_.TensorProduct.smul_tmul'] }

@[simp] private lemma graftTensorMR_tmul (u₁ u₂ v₁ v₂ : MalvenutoReutenauer R) :
    graftTensorMR (u₁ ⊗ₜ[R] u₂) (v₁ ⊗ₜ[R] v₂) = (u₁ * v₁) ⊗ₜ[R] graftMR u₂ v₂ := by
  simp [graftTensorMR]

private lemma map_graftTensor (U V : LodayRonco R ⊗[R] LodayRonco R) :
    _root_.TensorProduct.map (toMalvenutoReutenauerLinear R) (toMalvenutoReutenauerLinear R)
        (graftTensor U V) =
      graftTensorMR (_root_.TensorProduct.map (toMalvenutoReutenauerLinear R)
          (toMalvenutoReutenauerLinear R) U)
        (_root_.TensorProduct.map (toMalvenutoReutenauerLinear R)
          (toMalvenutoReutenauerLinear R) V) := by
  induction U using _root_.TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul _ _ => induction V using _root_.TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul _ _ => simp only [_root_.TensorProduct.map_tmul, graftTensor_tmul,
        graftTensorMR_tmul, toMalvenutoReutenauerLinear_mul, toMalvenutoReutenauerLinear_graftLin]

private def sumOptionEquiv (α β : Type*) : α ⊕ Option β ≃ Option (α ⊕ β) where
  toFun | .inl a => some (.inl a) | .inr none => none | .inr (some b) => some (.inr b)
  invFun | none => .inr none | some (.inl a) => .inl a | some (.inr b) => .inr (some b)
  left_inv x := by rcases x with a | (⟨⟩ | b) <;> rfl
  right_inv x := by rcases x with ⟨⟩ | (a | b) <;> rfl

private def insertShufflePerm {k m a b : ℕ} (hk : k + m = a + b)
    (hk1 : k + (m + 1) = a + b + 1) (r₀ : Fin (m + 1)) (a₀ : Fin (a + b + 1))
    (w : Equiv.Perm (Fin (k + m))) : Equiv.Perm (Fin (k + (m + 1))) :=
  (finSumFinEquiv.symm.trans <| (Equiv.sumCongr (Equiv.refl (Fin k)) (finSuccEquiv' r₀)).trans <|
    (sumOptionEquiv (Fin k) (Fin m)).trans <|
    (Equiv.optionCongr (finSumFinEquiv.trans (w.trans (finCongr hk)))).trans
    (finSuccEquiv' a₀).symm).trans (finCongr hk1.symm)

private lemma insertShufflePerm_castAdd {k m a b : ℕ} (hk : k + m = a + b)
    (hk1 : k + (m + 1) = a + b + 1) (r₀ : Fin (m + 1)) (a₀ : Fin (a + b + 1))
    (w : Equiv.Perm (Fin (k + m))) (i : Fin k) :
    insertShufflePerm hk hk1 r₀ a₀ w (Fin.castAdd (m + 1) i) =
      finCongr hk1.symm (a₀.succAbove (finCongr hk (w (Fin.castAdd m i)))) := by
  simp [insertShufflePerm, sumOptionEquiv]

private lemma insertShufflePerm_natAdd_self {k m a b : ℕ} (hk : k + m = a + b)
    (hk1 : k + (m + 1) = a + b + 1) (r₀ : Fin (m + 1)) (a₀ : Fin (a + b + 1))
    (w : Equiv.Perm (Fin (k + m))) :
    insertShufflePerm hk hk1 r₀ a₀ w (Fin.natAdd k r₀) = finCongr hk1.symm a₀ := by
  simp [insertShufflePerm, sumOptionEquiv]

private lemma insertShufflePerm_natAdd_succAbove {k m a b : ℕ} (hk : k + m = a + b)
    (hk1 : k + (m + 1) = a + b + 1) (r₀ : Fin (m + 1)) (a₀ : Fin (a + b + 1))
    (w : Equiv.Perm (Fin (k + m))) (j : Fin m) :
    insertShufflePerm hk hk1 r₀ a₀ w (Fin.natAdd k (r₀.succAbove j)) =
      finCongr hk1.symm (a₀.succAbove (finCongr hk (w (Fin.natAdd k j)))) := by
  simp [insertShufflePerm, sumOptionEquiv]

private lemma shuffleSplit_insertMaxAt_of_ge {k m a b : ℕ} (hk : k + m = a + b)
    (hk1 : k + (m + 1) = a + b + 1) (k₁ : ℕ) (hk₁ : k₁ ≤ a) (hm₁ : a - k₁ < m + 1)
    (π : Equiv.Perm (Fin (a + b)))
    (hw_lt : ∀ j : Fin m, (shuffleSplitShuffle k m ((finCongr hk.symm).permCongr π)
      (Fin.natAdd k j)).val < a ↔ j.val < a - k₁) :
    let a₀ : Fin (a + b + 1) := ⟨a, Nat.lt_succ_of_le (Nat.le_add_right a b)⟩
    let r₀ : Fin (m + 1) := ⟨a - k₁, hm₁⟩
    let σ' := (finCongr hk1.symm).permCongr (insertMaxAt a₀ π)
    let π' := (finCongr hk.symm).permCongr π
    shuffleSplitLeft k (m + 1) σ' = shuffleSplitLeft k m π' ∧
      shuffleSplitRight k (m + 1) σ' = insertMaxAt r₀ (shuffleSplitRight k m π') := by
  intro a₀ r₀ σ' π'
  let π₁ := shuffleSplitLeft k m π'; let π₂ := shuffleSplitRight k m π'
  let w := shuffleSplitShuffle k m π'; let W := insertShufflePerm hk hk1 r₀ a₀ w
  have hw_shuf := isShufflePerm_iff.mp (isShufflePerm_shuffleSplitShuffle k m π')
  have hW_shuf : IsShufflePerm k (m + 1) W := by
    refine isShufflePerm_iff.mpr ⟨fun i₁ i₂ hi ↦ ?_, fun x₁ x₂ hx ↦ ?_⟩
    · rw [Fin.lt_def, insertShufflePerm_castAdd, insertShufflePerm_castAdd]
      simp only [finCongr_apply, Fin.val_cast]
      exact (Fin.succAboveOrderEmb a₀).strictMono (hw_shuf.1 hi)
    · have hlt_val {x : Fin (m + 1)} (hx : x.val < a - k₁) :
          (W (Fin.natAdd k x)).val = (w (Fin.natAdd k ⟨x.val, by omega⟩)).val ∧
            (w (Fin.natAdd k ⟨x.val, by omega⟩)).val < a := by
        let j : Fin m := ⟨x.val, by omega⟩
        have hwj := (hw_lt j).mpr hx
        have hx' : x = r₀.succAbove j := (Fin.ext (by
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa [r₀, j] using hx))]
          rfl)).symm
        rw [congrArg (fun t ↦ (W (Fin.natAdd k t)).val) hx', insertShufflePerm_natAdd_succAbove,
          finCongr_apply, Fin.val_cast,
          Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa [a₀] using hwj))]
        exact ⟨rfl, hwj⟩
      have hgt_val {x : Fin (m + 1)} (hx : a - k₁ < x.val) :
          (W (Fin.natAdd k x)).val = (w (Fin.natAdd k ⟨x.val - 1, by omega⟩)).val + 1 ∧
            a ≤ (w (Fin.natAdd k ⟨x.val - 1, by omega⟩)).val := by
        let j : Fin m := ⟨x.val - 1, by omega⟩
        have hwj : a ≤ (w (Fin.natAdd k j)).val := by
          by_contra! h; have h' := (hw_lt j).mp h; dsimp [j] at h'; omega
        have hx' : x = r₀.succAbove j := (Fin.ext (by
          rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp [r₀, j]; omega))]
          simp only [Fin.val_succ, j]; omega)).symm
        rw [congrArg (fun t ↦ (W (Fin.natAdd k t)).val) hx', insertShufflePerm_natAdd_succAbove,
          finCongr_apply, Fin.val_cast, Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr hwj)]
        exact ⟨rfl, hwj⟩
      have hx_val : x₁.val < x₂.val := hx
      rcases lt_trichotomy x₁.val (a - k₁) with h1 | h1 | h1 <;>
        rcases lt_trichotomy x₂.val (a - k₁) with h2 | h2 | h2 <;> try (exfalso; omega)
      · rw [Fin.lt_def, (hlt_val h1).1, (hlt_val h2).1]; exact Fin.lt_def.mp (hw_shuf.2 hx)
      · rw [Fin.lt_def, (hlt_val h1).1, show x₂ = r₀ from Fin.ext h2,
          insertShufflePerm_natAdd_self]; exact (hlt_val h1).2
      · have := (hlt_val h1).2; have := (hgt_val h2).2
        rw [Fin.lt_def, (hlt_val h1).1, (hgt_val h2).1]; omega
      · have := (hgt_val h2).2; rw [Fin.lt_def, show x₁ = r₀ from Fin.ext h1,
          insertShufflePerm_natAdd_self, (hgt_val h2).1]
        simp only [finCongr_apply, Fin.val_cast, a₀]; omega
      · rw [Fin.lt_def, (hgt_val h1).1, (hgt_val h2).1]
        have := Fin.lt_def.mp (hw_shuf.2 (show (⟨x₁.val - 1, by omega⟩ : Fin m) <
          ⟨x₂.val - 1, by omega⟩ by simp only [Fin.lt_def]; omega))
        dsimp only [w] at *; omega
  have hmul : concatPerm π₁ (insertMaxAt r₀ π₂) * W⁻¹ = σ' := by
    refine mul_inv_eq_iff_eq_mul.mpr ?_
    have hπw (z : Fin (k + m)) : (π (finCongr hk (w z))).val = (concatPerm π₁ π₂ z).val := by
      simpa [π', Equiv.Perm.mul_apply, permCongr_finCongr_val] using congrArg
        (fun f : Equiv.Perm (Fin (k + m)) ↦ (f z).val) (concatPerm_shuffleSplit k m π').symm
    ext y; refine Fin.addCases (m := k) (n := m + 1) (fun i ↦ ?_) (fun x ↦ ?_) y
    · rw [Equiv.Perm.mul_apply, concatPerm_castAdd, insertShufflePerm_castAdd,
        permCongr_finCongr_val, Equiv.symm_apply_apply, insertMaxAt_apply_succAbove]
      simpa [concatPerm_castAdd] using (hπw (Fin.castAdd m i)).symm
    · rcases eq_or_ne x r₀ with rfl | hxne
      · rw [Equiv.Perm.mul_apply, concatPerm_natAdd, insertMaxAt_apply_self,
          insertShufflePerm_natAdd_self, permCongr_finCongr_val, Equiv.symm_apply_apply,
          insertMaxAt_apply_self]; simp only [Fin.val_natAdd, Fin.val_last]; omega
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxne
        rw [Equiv.Perm.mul_apply, concatPerm_natAdd, insertMaxAt_apply_succAbove,
          insertShufflePerm_natAdd_succAbove, permCongr_finCongr_val, Equiv.symm_apply_apply,
          insertMaxAt_apply_succAbove]
        have := hπw (Fin.natAdd k j)
        rw [concatPerm_natAdd, Fin.val_natAdd, finCongr_apply] at this
        simp only [finCongr_apply, Fin.val_castSucc, Fin.val_natAdd]; omega
  obtain ⟨hL, hR, _⟩ := eq_shuffleSplit_of_mul_inv (mem_shufflesFinset.mpr hW_shuf) hmul
  exact ⟨hL.symm, hR.symm⟩

private lemma card_filter_castAdd_shuffleSplitShuffle {k₁ m₁ a k₂ m₂ b : ℕ}
    (hp : k₁ + m₁ = a) (hq : k₂ + m₂ = b) (hk : (k₁ + k₂) + (m₁ + m₂) = a + b)
    (ρ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b))
    (α₁ : Equiv.Perm (Fin (k₁ + k₂))) (α₂ : Equiv.Perm (Fin (m₁ + m₂))) :
    (Finset.univ.filter fun i : Fin (k₁ + k₂) ↦
      (shuffleSplitShuffle (k₁ + k₂) (m₁ + m₂) ((finCongr hk.symm).permCongr
        (spliceShuffle hp hq α₁ α₂ * concatPerm ρ τ)) (Fin.castAdd (m₁ + m₂) i)).val < a).card =
      k₁ := by
  let π := spliceShuffle hp hq α₁ α₂ * concatPerm ρ τ
  let π' := (finCongr hk.symm).permCongr π
  let w := shuffleSplitShuffle (k₁ + k₂) (m₁ + m₂) π'
  have hz (z) : (π (finCongr hk (w z))).val =
      (concatPerm (shuffleSplitLeft (k₁ + k₂) (m₁ + m₂) π')
        (shuffleSplitRight (k₁ + k₂) (m₁ + m₂) π') z).val := by
    simpa [π', Equiv.Perm.mul_apply, permCongr_finCongr_val] using congrArg
      (fun f : Equiv.Perm (Fin ((k₁ + k₂) + (m₁ + m₂))) ↦ (f z).val)
      (concatPerm_shuffleSplit (k₁ + k₂) (m₁ + m₂) π').symm
  rw [show (Finset.univ.filter fun i : Fin (k₁ + k₂) ↦
      (w (Fin.castAdd (m₁ + m₂) i)).val < a).card =
      (Finset.univ.filter fun x : Fin a ↦
        (spliceShuffle hp hq α₁ α₂ (Fin.castAdd b x)).val < k₁ + k₂).card from by
    refine Finset.card_bij (fun i hi ↦ ρ ⟨(w (Fin.castAdd (m₁ + m₂) i)).val,
        (Finset.mem_filter.mp hi).2⟩) (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      (fun _ _ _ _ hEq ↦ Fin.castAdd_injective _ _
        (w.injective (Fin.ext (Fin.mk.inj (ρ.injective hEq))))) (fun x hx ↦ ?_)
    · have h1 : finCongr hk (w (Fin.castAdd (m₁ + m₂) i)) = Fin.castAdd b
          ⟨(w (Fin.castAdd (m₁ + m₂) i)).val, (Finset.mem_filter.mp hi).2⟩ := rfl
      have h2 : (π (finCongr hk (w (Fin.castAdd (m₁ + m₂) i)))).val < k₁ + k₂ := by
        rw [hz, concatPerm_castAdd, Fin.val_castAdd]; exact (shuffleSplitLeft _ _ π' i).isLt
      dsimp only [π] at h2; rwa [h1, Equiv.Perm.mul_apply, concatPerm_castAdd] at h2
    · let y : Fin (a + b) := Fin.castAdd b (ρ⁻¹ x)
      have hy_lt : (π y).val < k₁ + k₂ := by
        dsimp only [π, y]; rw [Equiv.Perm.mul_apply, concatPerm_castAdd]
        simpa using (Finset.mem_filter.mp hx).2
      refine Fin.addCases (m := k₁ + k₂) (n := m₁ + m₂) (fun i hi ↦ ?_) (fun j hj ↦ ?_)
        (w⁻¹ (finCongr hk.symm y)) (w.apply_symm_apply _)
      · have hiu : (w (Fin.castAdd (m₁ + m₂) i)).val < a := by
          have := congrArg Fin.val hi
          simp only [y, finCongr_apply, Fin.val_cast, Fin.val_castAdd] at this
          rw [this]; exact (ρ⁻¹ x).isLt
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiu⟩, ?_⟩
        rw [show (⟨(w (Fin.castAdd (m₁ + m₂) i)).val, hiu⟩ : Fin a) = ρ⁻¹ x from
          Fin.ext (by have := congrArg Fin.val hi; simpa [y] using this)]; simp
      · exfalso; have hge : k₁ + k₂ ≤ (π (finCongr hk (w (Fin.natAdd (k₁ + k₂) j)))).val := by
          rw [hz, concatPerm_natAdd, Fin.val_natAdd]; omega
        rw [show finCongr hk (w (Fin.natAdd (k₁ + k₂) j)) = y from by rw [hj]; ext; simp] at hge
        omega]
  exact card_lt_spliceShuffle hp hq α₁ α₂

private lemma shuffleSplitLeft_eq_of_zero {p q : ℕ} (hq : q = 0) (τ : Equiv.Perm (Fin (p + q))) :
    shuffleSplitLeft p q τ = (finCongr (by omega : p + q = p)).permCongr τ := by
  subst hq; rw [shuffleSplitLeft_zero_right]; ext x; simp

private lemma shuffleSplitLeft_congr {p q q' : ℕ} (hq : q = q') (σ : Equiv.Perm (Fin (p + q))) :
    shuffleSplitLeft p q σ =
      shuffleSplitLeft p q' ((finCongr (by subst hq; rfl)).permCongr σ) := by
  subst hq; exact congrArg (shuffleSplitLeft p q) (by ext; simp)

private lemma shuffleSplitRight_congr {p q q' : ℕ} (hq : q = q') (σ : Equiv.Perm (Fin (p + q))) :
    (finCongr hq).permCongr (shuffleSplitRight p q σ) =
      shuffleSplitRight p q' ((finCongr (by subst hq; rfl)).permCongr σ) := by
  subst hq; exact (by ext; simp : (finCongr rfl).permCongr (shuffleSplitRight p q σ) =
    shuffleSplitRight p q σ).trans (congrArg (shuffleSplitRight p q) (by ext; simp))

private lemma comul_of_split_last (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Coalgebra.comul (R := R) (MalvenutoReutenauer.of n σ) =
      MalvenutoReutenauer.of n σ ⊗ₜ[R] 1 +
        ∑ k ∈ (Finset.range n).attach,
          let σ' := (finCongr (Nat.add_sub_of_le
            (Nat.le_of_lt (Finset.mem_range.mp k.property))).symm).permCongr σ
          MalvenutoReutenauer.of (R := R) k.val (shuffleSplitLeft k.val (n - k.val) σ') ⊗ₜ[R]
            MalvenutoReutenauer.of (n - k.val) (shuffleSplitRight k.val (n - k.val) σ') := by
  rw [MalvenutoReutenauer.comul_of_eq_sum_range]
  let lastIdx : ↥(Finset.range (n + 1)) := ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n)⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_attach _ lastIdx)]; congr 1
  · dsimp only [lastIdx]; have hm : n - n = 0 := Nat.sub_self n
    rw [show shuffleSplitLeft n (n - n)
        ((finCongr (Nat.add_sub_of_le (Nat.le_refl n)).symm).permCongr σ) = σ by
          rw [shuffleSplitLeft_eq_of_zero hm]; ext x; simp,
      show MalvenutoReutenauer.of (R := R) (n - n) (shuffleSplitRight n (n - n)
        ((finCongr (Nat.add_sub_of_le (Nat.le_refl n)).symm).permCongr σ)) = 1 by
          rw [← MalvenutoReutenauer.of_permCongr_finCongr hm, MalvenutoReutenauer.of_zero_eq_one]]
  · refine Finset.sum_bij (fun k hk ↦ (⟨k.val, Finset.mem_range.mpr (by
        have := Finset.mem_range.mp k.property
        have : k.val ≠ n := fun h ↦ (Finset.mem_erase.mp hk).1 (Subtype.ext h); omega)⟩ :
        ↥(Finset.range n)))
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥(Finset.range n) → ℕ) h))
      (fun k _ ↦ ⟨⟨k.val, Finset.mem_range.mpr
          (Nat.lt_succ_of_lt (Finset.mem_range.mp k.property))⟩,
        Finset.mem_erase.mpr ⟨fun h ↦ by
            have := Finset.mem_range.mp k.property; have hv := congrArg Subtype.val h
            dsimp [lastIdx] at hv; omega,
          Finset.mem_attach _ _⟩, rfl⟩) (fun _ _ ↦ rfl)

private lemma comul_node_inner_sum {a b : ℕ} (ρ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) :
    (∑ ij ∈ (Finset.antidiagonal a).attach, ∑ uv ∈ (Finset.antidiagonal b).attach,
        graftTensorMR
          (MalvenutoReutenauer.of (R := R) ij.val.1 (shuffleSplitLeft ij.val.1 ij.val.2
            ((finCongr (Finset.mem_antidiagonal.mp ij.property).symm).permCongr ρ)) ⊗ₜ[R]
            MalvenutoReutenauer.of ij.val.2 (shuffleSplitRight ij.val.1 ij.val.2
              ((finCongr (Finset.mem_antidiagonal.mp ij.property).symm).permCongr ρ)))
          (MalvenutoReutenauer.of uv.val.1 (shuffleSplitLeft uv.val.1 uv.val.2
            ((finCongr (Finset.mem_antidiagonal.mp uv.property).symm).permCongr τ)) ⊗ₜ[R]
            MalvenutoReutenauer.of uv.val.2 (shuffleSplitRight uv.val.1 uv.val.2
              ((finCongr (Finset.mem_antidiagonal.mp uv.property).symm).permCongr τ)))) =
      ∑ x ∈ (Finset.range (a + b + 1)).attach ×ˢ shufflesFinset a b,
        let π' := (finCongr (Nat.add_sub_of_le (Nat.le_of_lt
          (Finset.mem_range.mp x.1.property))).symm).permCongr
            (insertMaxAt ⟨a, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩ (x.2 * concatPerm ρ τ))
        MalvenutoReutenauer.of (R := R) x.1.val
            (shuffleSplitLeft x.1.val (a + b + 1 - x.1.val) π') ⊗ₜ[R]
          MalvenutoReutenauer.of (a + b + 1 - x.1.val)
            (shuffleSplitRight x.1.val (a + b + 1 - x.1.val) π') := by
  have mp {n : ℕ} {x : ℕ × ℕ} (h : x ∈ Finset.antidiagonal n) : x.1 + x.2 = n :=
    Finset.mem_antidiagonal.mp h
  let D := ((Finset.antidiagonal a).attach ×ˢ (Finset.antidiagonal b).attach).sigma
    fun pq ↦ shufflesFinset pq.1.val.1 pq.2.val.1 ×ˢ shufflesFinset pq.1.val.2 pq.2.val.2
  calc _ = ∑ s ∈ D,
          let ρ' := (finCongr (mp s.1.1.property).symm).permCongr ρ
          let τ' := (finCongr (mp s.1.2.property).symm).permCongr τ
          MalvenutoReutenauer.of (s.1.1.val.1 + s.1.2.val.1) (s.2.1 * concatPerm
              (shuffleSplitLeft s.1.1.val.1 s.1.1.val.2 ρ')
              (shuffleSplitLeft s.1.2.val.1 s.1.2.val.2 τ')) ⊗ₜ[R]
            MalvenutoReutenauer.of (s.1.1.val.2 + s.1.2.val.2 + 1)
              (insertMaxAt ⟨s.1.1.val.2, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩ (s.2.2 *
                concatPerm (shuffleSplitRight s.1.1.val.1 s.1.1.val.2 ρ')
                  (shuffleSplitRight s.1.2.val.1 s.1.2.val.2 τ'))) := by
        rw [Finset.sum_sigma, Finset.sum_product]
        refine Finset.sum_congr rfl fun ij _ ↦ Finset.sum_congr rfl fun uv _ ↦ ?_
        rw [Finset.sum_product, graftTensorMR_tmul, MalvenutoReutenauer.of_mul_of, graftMR_of,
          _root_.TensorProduct.sum_tmul]; simp_rw [_root_.TensorProduct.tmul_sum]
    _ = _ := by
      let Φ : ∀ s ∈ D, ↥(Finset.range (a + b + 1)) × Equiv.Perm (Fin (a + b)) := fun s _ ↦
        (⟨s.1.1.val.1 + s.1.2.val.1, Finset.mem_range.mpr
            (by have := mp s.1.1.property; have := mp s.1.2.property; omega)⟩,
          spliceShuffle (mp s.1.1.property) (mp s.1.2.property) s.2.1 s.2.2)
      refine Finset.sum_bij Φ (fun s hs ↦ Finset.mem_product.mpr ⟨Finset.mem_attach _ _,
          mem_shufflesFinset.mpr
            (isShufflePerm_spliceShuffle (mp s.1.1.property) (mp s.1.2.property)
              (mem_shufflesFinset.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hs).2).1)
              (mem_shufflesFinset.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hs).2).2))⟩)
        (fun s₁ _ s₂ _ hEq ↦ ?_) (fun z hz ↦ ?_) (fun s _ ↦ ?_)
      · rcases s₁ with ⟨⟨p₁₂, q₁₂⟩, α₁, α₂⟩; rcases s₂ with ⟨⟨p₁₂', q₁₂'⟩, α₁', α₂'⟩
        have hα : spliceShuffle (mp p₁₂.property) (mp q₁₂.property) α₁ α₂ =
            spliceShuffle (mp p₁₂'.property) (mp q₁₂'.property) α₁' α₂' := congrArg Prod.snd hEq
        have ha : p₁₂.val.1 + q₁₂.val.1 = p₁₂'.val.1 + q₁₂'.val.1 :=
          congrArg (fun x ↦ x.1.val) hEq
        have hc₁ := card_lt_spliceShuffle (mp p₁₂.property) (mp q₁₂.property) α₁ α₂
        rw [hα, ha] at hc₁
        have hp₁ : p₁₂.val.1 = p₁₂'.val.1 :=
          hc₁.symm.trans (card_lt_spliceShuffle (mp p₁₂'.property) (mp q₁₂'.property) α₁' α₂')
        have hp_eq : p₁₂ = p₁₂' := Subtype.ext (Prod.ext hp₁ (by
          have := mp p₁₂.property; have := mp p₁₂'.property; omega))
        have hq_eq : q₁₂ = q₁₂' := Subtype.ext (Prod.ext (by subst hp_eq; omega)
          (by have := mp q₁₂.property; have := mp q₁₂'.property; subst hp_eq; omega))
        subst hp_eq; subst hq_eq; obtain ⟨rfl, rfl⟩ := spliceShuffle_inj _ _ hα; rfl
      · rcases z with ⟨⟨k, hk_mem⟩, α⟩
        have hα := mem_shufflesFinset.mp (Finset.mem_product.mp hz).2
        let k₁ := (Finset.univ.filter fun i : Fin a ↦ (α (Fin.castAdd b i)).val < k).card
        let k₂ := (Finset.univ.filter fun j : Fin b ↦ (α (Fin.natAdd a j)).val < k).card
        have hp : k₁ + (a - k₁) = a := Nat.add_sub_of_le
          (by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin a)) _)
        have hq : k₂ + (b - k₂) = b := Nat.add_sub_of_le
          (by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin b)) _)
        have ha : k₁ + k₂ = k :=
          card_filter_castAdd_add_natAdd α (Nat.le_of_lt_succ (Finset.mem_range.mp hk_mem))
        have hL : ∀ i : Fin a, (α (Fin.castAdd b i)).val < k₁ + k₂ ↔ i.val < k₁ := fun i ↦ by
          rw [ha]; exact lt_card_filter_of_strictMono
            (fun _ _ h ↦ Fin.lt_def.mp ((isShufflePerm_iff.mp hα).1 h)) k i
        have hR : ∀ j : Fin b, (α (Fin.natAdd a j)).val < k₁ + k₂ ↔ j.val < k₂ := fun j ↦ by
          rw [ha]; exact lt_card_filter_of_strictMono
            (fun _ _ h ↦ Fin.lt_def.mp ((isShufflePerm_iff.mp hα).2 h)) k j
        obtain ⟨α₁, hα₁, α₂, hα₂, hsp⟩ := exists_spliceShuffle_of_threshold hp hq hα hL hR
        exact ⟨⟨(⟨(k₁, a - k₁), Finset.mem_antidiagonal.mpr hp⟩,
            ⟨(k₂, b - k₂), Finset.mem_antidiagonal.mpr hq⟩), (α₁, α₂)⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_attach _ _,
            Finset.mem_attach _ _⟩, Finset.mem_product.mpr ⟨hα₁, hα₂⟩⟩,
          Prod.ext (Subtype.ext ha) hsp⟩
      · have hp := mp s.1.1.property; have hq := mp s.1.2.property
        let k₁ := s.1.1.val.1; let m₁ := s.1.1.val.2
        let k₂ := s.1.2.val.1; let m₂ := s.1.2.val.2
        have hkm : (k₁ + k₂) + (m₁ + m₂) = a + b := by omega
        have hkm1 : (k₁ + k₂) + ((m₁ + m₂) + 1) = a + b + 1 := by omega
        have hsub : (a + b + 1) - (k₁ + k₂) = m₁ + m₂ + 1 := by omega
        let π := spliceShuffle hp hq s.2.1 s.2.2 * concatPerm ρ τ
        let π' := (finCongr hkm.symm).permCongr π
        let w := shuffleSplitShuffle (k₁ + k₂) (m₁ + m₂) π'
        have hw_lt : ∀ j : Fin (m₁ + m₂),
            (w (Fin.natAdd (k₁ + k₂) j)).val < a ↔ j.val < a - k₁ := fun j ↦ by
          have hL := card_filter_castAdd_shuffleSplitShuffle hp hq hkm ρ τ s.2.1 s.2.2
          have hsum := card_filter_castAdd_add_natAdd w (by omega : a ≤ (k₁ + k₂) + (m₁ + m₂))
          have hR : (Finset.univ.filter fun j' : Fin (m₁ + m₂) ↦
              (w (Fin.natAdd (k₁ + k₂) j')).val < a).card = a - k₁ := by
            have : k₁ ≤ a := by dsimp [k₁]; omega
            rw [show (Finset.univ.filter fun i : Fin (k₁ + k₂) ↦
              (w (Fin.castAdd (m₁ + m₂) i)).val < a).card = k₁ from hL] at hsum; omega
          rw [← hR]; exact lt_card_filter_of_strictMono
            (fun _ _ h ↦ Fin.lt_def.mp ((isShufflePerm_iff.mp
              (isShufflePerm_shuffleSplitShuffle (k₁ + k₂) (m₁ + m₂) π')).2 h)) a j
        have hs_split := shuffleSplit_insertMaxAt_of_ge hkm hkm1 k₁ (by omega)
          (by omega : a - k₁ < (m₁ + m₂) + 1) π hw_lt
        have hsp := shuffleSplit_spliceShuffle hp hq ρ τ s.2.1 s.2.2 hkm
        let σ₀ := insertMaxAt ⟨a, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩ π
        have hcongr_σ : (finCongr (by omega : (k₁ + k₂) + ((a + b + 1) - (k₁ + k₂)) =
              (k₁ + k₂) + (m₁ + m₂ + 1))).permCongr ((finCongr (Nat.add_sub_of_le
                (by omega : k₁ + k₂ ≤ a + b + 1)).symm).permCongr σ₀) =
            (finCongr hkm1.symm).permCongr σ₀ := by ext z; simp
        dsimp only [Φ]; congr 1
        · rw [shuffleSplitLeft_congr hsub, hcongr_σ, hs_split.1, hsp.1]
        · rw [← MalvenutoReutenauer.of_permCongr_finCongr hsub, shuffleSplitRight_congr hsub,
            hcongr_σ, hs_split.2, hsp.2]; congr 2; ext
          simp [show a - k₁ = s.1.1.val.2 from by dsimp [k₁]; omega]

private lemma comul_toMalvenutoReutenauerLinear_node_aux (l r : BinaryTree Unit)
    (ihl : Coalgebra.comul (R := R) (toMalvenutoReutenauerLinear R (of l)) =
      _root_.TensorProduct.map (toMalvenutoReutenauerLinear R) (toMalvenutoReutenauerLinear R)
        (Coalgebra.comul (R := R) (of l)))
    (ihr : Coalgebra.comul (R := R) (toMalvenutoReutenauerLinear R (of r)) =
      _root_.TensorProduct.map (toMalvenutoReutenauerLinear R) (toMalvenutoReutenauerLinear R)
        (Coalgebra.comul (R := R) (of r))) :
    Coalgebra.comul (R := R) (toMalvenutoReutenauerLinear R (of (l △ r))) =
      _root_.TensorProduct.map (toMalvenutoReutenauerLinear R) (toMalvenutoReutenauerLinear R)
        (Coalgebra.comul (R := R) (of (l △ r))) := by
  have hc (t : BinaryTree Unit) :
      Coalgebra.comul (R := R) (toMalvenutoReutenauerLinear R (of t)) =
        ∑ σ ∈ treeFiber t, ∑ ij ∈ (Finset.antidiagonal t.numNodes).attach,
          let σ' := (finCongr (Finset.mem_antidiagonal.mp ij.property).symm).permCongr σ
          MalvenutoReutenauer.of (R := R) ij.val.1 (shuffleSplitLeft ij.val.1 ij.val.2 σ') ⊗ₜ[R]
            MalvenutoReutenauer.of ij.val.2 (shuffleSplitRight ij.val.1 ij.val.2 σ') := by
    rw [toMalvenutoReutenauerLinear_of, map_sum]; simp_rw [MalvenutoReutenauer.comul_of]
  have hsl : ∀ {α : Type} (s : Finset α)
      (f : α → MalvenutoReutenauer R ⊗[R] MalvenutoReutenauer R)
      (y : MalvenutoReutenauer R ⊗[R] MalvenutoReutenauer R),
      graftTensorMR (∑ a ∈ s, f a) y = ∑ a ∈ s, graftTensorMR (f a) y := fun s f y ↦ by
    rw [map_sum, LinearMap.sum_apply]
  rw [comul_of_node, map_add, _root_.TensorProduct.map_tmul, toMalvenutoReutenauerLinear_one,
    map_graftTensor, ← ihl, ← ihr]
  conv_lhs =>
    rw [toMR_of_node_eq l r, map_sum]
    simp only [comul_of_split_last (l.numNodes + r.numNodes + 1), Finset.sum_add_distrib,
      ← _root_.TensorProduct.sum_tmul, ← toMR_of_node_eq l r]
    arg 2; rw [sum_treeFiber_node_finCongr l r (fun π ↦
      ∑ k ∈ (Finset.range (l.numNodes + r.numNodes + 1)).attach,
        let π' := (finCongr (Nat.add_sub_of_le (Nat.le_of_lt
          (Finset.mem_range.mp k.property))).symm).permCongr π
        MalvenutoReutenauer.of (R := R) k.val
            (shuffleSplitLeft k.val (l.numNodes + r.numNodes + 1 - k.val) π') ⊗ₜ[R]
          MalvenutoReutenauer.of (l.numNodes + r.numNodes + 1 - k.val)
            (shuffleSplitRight k.val (l.numNodes + r.numNodes + 1 - k.val) π'))]
    enter [2, ρ, 2, τ]; rw [Finset.sum_comm, ← Finset.sum_product']
  conv_rhs => arg 2; rw [hc l, hc r]; simp only [hsl]; enter [2, ρ, 2, ij]; simp only [map_sum]
  congr 1; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  rw [Finset.sum_comm (s := (Finset.antidiagonal l.numNodes).attach) (t := treeFiber r)]
  exact Finset.sum_congr rfl fun τ _ ↦ (comul_node_inner_sum ρ τ).symm

/-- Comultiplicativity of `toMalvenutoReutenauerLinear R` on basis trees `of t`. -/
theorem comul_toMalvenutoReutenauerLinear_of (t : BinaryTree Unit) :
    Coalgebra.comul (R := R) (toMalvenutoReutenauerLinear R (of t)) =
      _root_.TensorProduct.map (toMalvenutoReutenauerLinear R) (toMalvenutoReutenauerLinear R)
        (Coalgebra.comul (R := R) (of t)) := by
  induction t using BinaryTree.unitRecOn with
  | base =>
    rw [of_nil_eq_one, toMalvenutoReutenauerLinear_one, Bialgebra.comul_one, Bialgebra.comul_one,
      show (1 : LodayRonco R ⊗[R] LodayRonco R) = 1 ⊗ₜ[R] 1 from rfl,
      _root_.TensorProduct.map_tmul, toMalvenutoReutenauerLinear_one]; rfl
  | ind l r ihl ihr => exact comul_toMalvenutoReutenauerLinear_node_aux l r ihl ihr

/-- Comultiplicativity of `toMalvenutoReutenauerLinear R`. -/
theorem comul_toMalvenutoReutenauerLinear (x : LodayRonco R) :
    Coalgebra.comul (R := R) (toMalvenutoReutenauerLinear R x) =
      _root_.TensorProduct.map (toMalvenutoReutenauerLinear R) (toMalvenutoReutenauerLinear R)
        (Coalgebra.comul (R := R) x) := by
  induction x using induction_on with
  | zero => simp
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | smul_of _ _ => simp only [map_smul, comul_toMalvenutoReutenauerLinear_of]

/-- Counit compatibility of `toMalvenutoReutenauerLinear R`. -/
theorem counit_toMalvenutoReutenauerLinear (x : LodayRonco R) :
    Coalgebra.counit (R := R) (toMalvenutoReutenauerLinear R x) = Coalgebra.counit (R := R) x := by
  induction x using induction_on with
  | zero => simp
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | smul_of t _ =>
    simp only [map_smul, smul_eq_mul]; congr 1
    rw [toMalvenutoReutenauerLinear_of, map_sum, counit_of]
    by_cases ht : t = .nil
    · subst ht; rw [treeFiber_nil, Finset.sum_singleton, MalvenutoReutenauer.counit_of]; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht, Finset.sum_eq_zero]
      intro σ _; rw [MalvenutoReutenauer.counit_of, ite_eq_right_iff]
      exact fun h ↦ absurd (numNodes_eq_zero_iff.mp h) ht

end BialgHom

/-! ### 4. Bundled bialgebra embedding, evaluations, and Hopf antipode -/

section Embedding
variable {R : Type u} [CommSemiring R]

variable (R) in
/-- The canonical injective `R`-bialgebra embedding from `BinaryTree.LodayRonco R` into
`Equiv.Perm.MalvenutoReutenauer R`, sending `[t]` to `∑ σ ∈ treeFiber t, [σ]`. -/
noncomputable def toMalvenutoReutenauer : LodayRonco R →ₐc[R] MalvenutoReutenauer R where
  toLinearMap := toMalvenutoReutenauerLinear R
  counit_comp := linearMap_ext fun t ↦ counit_toMalvenutoReutenauerLinear (of t)
  map_comp_comul := linearMap_ext fun t ↦ (comul_toMalvenutoReutenauerLinear_of t).symm
  map_one' := toMalvenutoReutenauerLinear_one
  map_mul' := toMalvenutoReutenauerLinear_mul

/-- The underlying `R`-linear map of `toMalvenutoReutenauer R` is
`toMalvenutoReutenauerLinear R`. -/
theorem toMalvenutoReutenauer_toLinearMap :
    (toMalvenutoReutenauer R : LodayRonco R →ₗ[R] MalvenutoReutenauer R) =
      toMalvenutoReutenauerLinear R := by rfl

/-- Pointwise evaluation of `toMalvenutoReutenauer R` agrees with
`toMalvenutoReutenauerLinear R`. -/
@[grind =]
theorem toMalvenutoReutenauer_apply (x : LodayRonco R) :
    toMalvenutoReutenauer R x = toMalvenutoReutenauerLinear R x := by rfl

/-- Evaluation of `toMalvenutoReutenauer R` on a basis element `of t`. -/
@[simp, grind =]
theorem toMalvenutoReutenauer_of (t : BinaryTree Unit) :
    toMalvenutoReutenauer R (of t) =
      ∑ σ ∈ treeFiber t, MalvenutoReutenauer.of t.numNodes σ := toMalvenutoReutenauerLinear_of t

/-- Over any commutative semiring `R`, `toMalvenutoReutenauer R` is injective. -/
theorem toMalvenutoReutenauer_injective :
    Function.Injective (toMalvenutoReutenauer (R := R)) := toMalvenutoReutenauerLinear_injective

/-- Coordinate of `toMalvenutoReutenauer R x` at `(n, τ)` equals `coeff τ.permToTree x`. -/
@[simp, grind =]
theorem coeff_toMalvenutoReutenauer (n : ℕ) (τ : Equiv.Perm (Fin n)) (x : LodayRonco R) :
    MalvenutoReutenauer.coeff (R := R) n τ (toMalvenutoReutenauer R x) =
      LodayRonco.coeff (R := R) τ.permToTree x := coeff_toMalvenutoReutenauerLinear n τ x

/-- Unitality of `toMalvenutoReutenauer R`. -/
theorem toMalvenutoReutenauer_one : toMalvenutoReutenauer R (1 : LodayRonco R) = 1 := map_one _

/-- Multiplicativity of `toMalvenutoReutenauer R`. -/
theorem toMalvenutoReutenauer_mul (x y : LodayRonco R) :
    toMalvenutoReutenauer R (x * y) =
      toMalvenutoReutenauer R x * toMalvenutoReutenauer R y := map_mul _ x y

/-- Comultiplicativity of `toMalvenutoReutenauer R`. -/
theorem toMalvenutoReutenauer_comul (x : LodayRonco R) :
    Coalgebra.comul (R := R) (toMalvenutoReutenauer R x) =
      _root_.TensorProduct.map
        (toMalvenutoReutenauer R : LodayRonco R →ₗ[R] MalvenutoReutenauer R)
        (toMalvenutoReutenauer R : LodayRonco R →ₗ[R] MalvenutoReutenauer R)
        (Coalgebra.comul (R := R) x) :=
  (CoalgHomClass.map_comp_comul_apply (toMalvenutoReutenauer R) x).symm

/-- Counit preservation of `toMalvenutoReutenauer R`. -/
theorem toMalvenutoReutenauer_counit (x : LodayRonco R) :
    Coalgebra.counit (R := R) (toMalvenutoReutenauer R x) = Coalgebra.counit (R := R) x :=
  CoalgHomClass.counit_comp_apply (toMalvenutoReutenauer R) x

/-- Image of the single-vertex corolla basis element under `toMalvenutoReutenauer R`. -/
theorem toMalvenutoReutenauer_of_corolla :
    toMalvenutoReutenauer R (of BinaryTree.corolla) = MalvenutoReutenauer.of 1 1 := by
  rw [toMalvenutoReutenauer_of, treeFiber_corolla, Finset.sum_singleton]; rfl

/-- Image of `(of BinaryTree.corolla) ^ n` under `toMalvenutoReutenauer R` is the sum of all
permutations in `Equiv.Perm (Fin n)`. -/
theorem toMalvenutoReutenauer_of_corolla_pow (n : ℕ) :
    toMalvenutoReutenauer R ((of BinaryTree.corolla) ^ n) =
      ∑ σ : Equiv.Perm (Fin n), MalvenutoReutenauer.of n σ := by
  rw [of_corolla_pow, map_sum]; simp_rw [toMalvenutoReutenauer_of]
  rw [sum_treesOfNumNodesEq_treeFiber n (MalvenutoReutenauer.of (R := R) n),
    ← Finset.sum_attach (treesOfNumNodesEq n) fun t ↦
      ∑ σ ∈ treeFiber t, MalvenutoReutenauer.of (R := R) t.numNodes σ]
  exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun σ _ ↦
    (MalvenutoReutenauer.of_permCongr_finCongr _ σ).symm

/-- Explicit two-element permutation fiber `{ (132), (231) }` of `corolla △ corolla`. -/
theorem treeFiber_corolla_node_corolla :
    treeFiber (BinaryTree.corolla △ BinaryTree.corolla) =
      ({Equiv.swap (1 : Fin 3) 2,
        Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2} : Finset (Equiv.Perm (Fin 3))) := by
  let S : Finset (Equiv.Perm (Fin 3)) :=
    {Equiv.swap (1 : Fin 3) 2, Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2}
  have hsub : S ⊆ treeFiber (BinaryTree.corolla △ BinaryTree.corolla) := by
    intro σ hσ; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl
    · exact mem_treeFiber.mpr permToTree_swap_one_two
    · exact mem_treeFiber.mpr permToTree_cycle231
  have hcard : (treeFiber (BinaryTree.corolla △ BinaryTree.corolla) :
      Finset (Equiv.Perm (Fin 3))).card ≤ S.card := by
    rw [Finset.card_pair (by decide : Equiv.swap (1 : Fin 3) 2 ≠
        Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2),
      card_treeFiber_node, treeFiber_corolla, Finset.card_singleton]
    change (1 + 1).choose 1 * 1 * 1 ≤ 2; decide
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

/-- Image of `of (BinaryTree.corolla △ BinaryTree.corolla)` under `toMalvenutoReutenauer R`. -/
theorem toMalvenutoReutenauer_of_corolla_node_corolla :
    toMalvenutoReutenauer R (of (BinaryTree.corolla △ BinaryTree.corolla)) =
      MalvenutoReutenauer.of 3 (Equiv.swap (1 : Fin 3) 2) +
        MalvenutoReutenauer.of 3 (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) := by
  rw [toMalvenutoReutenauer_of]
  exact (congrArg (Finset.sum · (MalvenutoReutenauer.of (R := R) 3))
    treeFiber_corolla_node_corolla).trans (Finset.sum_pair (by decide))

end Embedding

section HopfAlgebra
variable {R : Type u} [CommRing R]

/-- Over any commutative ring `R`, `toMalvenutoReutenauer R` commutes with the Hopf antipode. -/
theorem toMalvenutoReutenauer_antipode (x : LodayRonco R) :
    toMalvenutoReutenauer R (HopfAlgebra.antipode R x) =
      HopfAlgebra.antipode R (toMalvenutoReutenauer R x) :=
  BialgHomClass.map_antipode (toMalvenutoReutenauer R) x

/-- Image of `HopfAlgebra.antipode R ((of BinaryTree.corolla) ^ n)` under
`toMalvenutoReutenauer R`. -/
theorem toMalvenutoReutenauer_antipode_of_corolla_pow (n : ℕ) :
    toMalvenutoReutenauer R (HopfAlgebra.antipode R ((of BinaryTree.corolla) ^ n)) =
      (-1 : R) ^ n • ∑ σ : Equiv.Perm (Fin n), MalvenutoReutenauer.of n σ := by
  rw [antipode_of_corolla_pow, map_pow, map_neg, toMalvenutoReutenauer_of_corolla,
    ← neg_one_smul R (MalvenutoReutenauer.of 1 1), smul_pow, ← toMalvenutoReutenauer_of_corolla,
    ← map_pow, toMalvenutoReutenauer_of_corolla_pow]

end HopfAlgebra

end BinaryTree.LodayRonco
