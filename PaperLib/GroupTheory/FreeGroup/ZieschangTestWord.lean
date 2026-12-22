module

public import PaperLib.GroupTheory.Automorphism.RoseNorm
public import PaperLib.GroupTheory.FreeGroup.FreeFactor

import PaperLib.GroupTheory.FreeGroup.SchreierRank
import PaperLib.GroupTheory.FreeGroup.TakahasiTurner
import PaperLib.GroupTheory.LimitGroup.Magnus
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.FreeGroup.Rank

/-!
# Zieschang Test Words, Characteristic Square-Commutator Subgroups, and Length Minimization

This module formalizes Zieschang's test words in finitely generated free groups (1966), the
characteristic square-commutator subgroup $G^2 [G, G]$, proper-retract exclusion via the Magnus
representation, test-element rigidity, and minimal reduced word length across all free bases:

1. **Characteristic square-commutator subgroup (`Group.squareCommutator`)**:
   $\{x^2 y : x \in G,\, y \in [G, G]\} \le G$, proved characteristic via
   $a^2 b^2 = (a b)^2 (b^{-1} [a^{-1}, b^{-1}] b)$, with even generator exponent sums in free
   groups (`FreeGroup.even_expSum_of_mem_squareCommutator`,
   `FreeGroupBasis.even_expSum_of_mem_squareCommutator`).
2. **Zieschang power and commutator products (`FreeGroup.powerProduct`,
   `FreeGroup.commutatorProduct`, `FreeGroupBasis.powerProduct`,
   `FreeGroupBasis.commutatorProduct`)**:
   $x_0^k \cdots x_{r-1}^k \in F_r$ and $[x_0, x_1] \cdots [x_{2n-2}, x_{2n-1}] \in F_{2n}$, with
   membership in `Group.squareCommutator` and `commutator`.
3. **Proper-retract exclusion and test-element rigidity**:
   for $k \ge 2$ and all $r, n \in \mathbb{N}$, neither product lies in a proper retract
   (`FreeGroup.not_mem_isProperRetract_powerProduct`,
   `FreeGroup.not_mem_isProperRetract_commutatorProduct`, and basis-relative versions), so both
   are test elements (`FreeGroup.isTestElement_powerProduct`,
   `FreeGroup.isTestElement_commutatorProduct`, and basis-relative versions).
4. **Basis word-length formulas and length minimization**:
   exact reduced lengths $r k$ and $4 n$ (`FreeGroupBasis.wordLength_powerProduct`,
   `FreeGroupBasis.wordLength_commutatorProduct`) and minimality across all free bases
   (`FreeGroupBasis.minimizesLength_powerProduct_two`,
   `FreeGroupBasis.minimizesLength_commutatorProduct`).

## Main declarations

- `Group.squareCommutator`, `Group.squareCommutator_def`, `Group.mem_squareCommutator_iff`,
  `Group.pow_two_mem_squareCommutator`, `Group.commutator_le_squareCommutator`,
  `Group.map_squareCommutator_le`, `Group.squareCommutator_characteristic`,
  `Group.squareCommutator_normal`, `FreeGroup.expSum_eq_zero_of_mem_commutator`,
  `FreeGroup.even_expSum_of_mem_squareCommutator`,
  `FreeGroupBasis.even_expSum_of_mem_squareCommutator`: characteristic square-commutator
  subgroup and exponent-sum parity.
- `FreeGroup.powerProduct`, `FreeGroup.commutatorProduct`, `FreeGroupBasis.powerProduct`,
  `FreeGroupBasis.commutatorProduct` (with `*_def` and subgroup membership theorems): Zieschang
  power products and commutator products.
- `FreeGroup.not_mem_isProperRetract_powerProduct`,
  `FreeGroupBasis.not_mem_isProperRetract_powerProduct`,
  `FreeGroup.not_mem_isProperRetract_commutatorProduct`,
  `FreeGroupBasis.not_mem_isProperRetract_commutatorProduct`,
  `FreeGroup.isTestElement_powerProduct`, `FreeGroupBasis.isTestElement_powerProduct`,
  `FreeGroup.isTestElement_commutatorProduct`, `FreeGroupBasis.isTestElement_commutatorProduct`:
  proper-retract exclusion and test-element theorems.
- `FreeGroupBasis.wordLength_powerProduct`, `FreeGroupBasis.minimizesLength_powerProduct_two`,
  `FreeGroupBasis.wordLength_commutatorProduct`,
  `FreeGroupBasis.minimizesLength_commutatorProduct`: basis word lengths and length minimization.

- H. Zieschang, *Über Automorphismen ebener diskontinuierlicher Gruppen*, Math. Ann. **166**
  (1966), 148–167;

## References

* Dongxiao Zhao, Qiang Zhang, *A note on test elements for monomorphisms of free groups*,
  arXiv:2408.13449 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u

open scoped commutatorElement Matrix

/-! ### 1. Characteristic Square-Commutator Subgroup -/

namespace Group

section SquareCommutator

private lemma sq_mul_sq_eq {G : Type*} [Group G] (a b : G) :
    a ^ 2 * b ^ 2 = (a * b) ^ 2 * (b⁻¹ * ⁅a⁻¹, b⁻¹⁆ * b) := by
  simp only [commutatorElement_def, sq, inv_inv]
  group

private lemma inv_sq_mul_eq {G : Type*} [Group G] (a y : G) :
    (a ^ 2 * y)⁻¹ = a⁻¹ ^ 2 * (a ^ 2 * y⁻¹ * a⁻¹ ^ 2) := by
  simp only [sq]
  group

/-- The characteristic **square-commutator subgroup** $G^2 [G, G] = \{x^2 y : x \in G,\, y \in
[G, G]\}$ of a group $G$. -/
def squareCommutator (G : Type*) [Group G] : Subgroup G where
  carrier := { g : G | ∃ x : G, ∃ y ∈ commutator G, g = x ^ 2 * y }
  one_mem' := ⟨1, 1, Subgroup.one_mem _, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨a, y, hy, rfl⟩ ⟨b, t, ht, rfl⟩
    have hcomm1 : b⁻¹ * ⁅a⁻¹, b⁻¹⁆ * b ∈ commutator G := by
      rw [commutator_def] at hy ⊢
      have h1 : ⁅a⁻¹, b⁻¹⁆ ∈ ⁅(⊤ : Subgroup G), ⊤⁆ :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      simpa using (Subgroup.commutator_normal (⊤ : Subgroup G) (⊤ : Subgroup G)).conj_mem _ h1 b⁻¹
    have hcomm2 : b⁻¹ ^ 2 * y * b ^ 2 ∈ commutator G := by
      rw [commutator_def] at hy ⊢
      have hconj := (Subgroup.commutator_normal (⊤ : Subgroup G) (⊤ : Subgroup G)).conj_mem
        _ hy (b⁻¹ ^ 2)
      simpa [inv_pow] using hconj
    refine ⟨a * b, (b⁻¹ * ⁅a⁻¹, b⁻¹⁆ * b) * (b⁻¹ ^ 2 * y * b ^ 2 * t),
      Subgroup.mul_mem _ hcomm1 (Subgroup.mul_mem _ hcomm2 ht), ?_⟩
    rw [← mul_assoc, ← mul_assoc, ← sq_mul_sq_eq]
    group
  inv_mem' := by
    rintro _ ⟨a, y, hy, rfl⟩
    have hcomm : a ^ 2 * y⁻¹ * a⁻¹ ^ 2 ∈ commutator G := by
      rw [commutator_def] at hy ⊢
      have hconj := (Subgroup.commutator_normal (⊤ : Subgroup G) (⊤ : Subgroup G)).conj_mem
        _ (Subgroup.inv_mem _ hy) (a ^ 2)
      simpa [inv_pow] using hconj
    exact ⟨a⁻¹, a ^ 2 * y⁻¹ * a⁻¹ ^ 2, hcomm, inv_sq_mul_eq a y⟩

/-- Carrier set characterization of `Group.squareCommutator`. -/
theorem squareCommutator_def (G : Type*) [Group G] :
    (squareCommutator G : Set G) = { g : G | ∃ x : G, ∃ y ∈ commutator G, g = x ^ 2 * y } := by
  rw [squareCommutator]
  rfl

/-- Membership characterization for `Group.squareCommutator`. -/
@[simp, grind =]
theorem mem_squareCommutator_iff {G : Type*} [Group G] {g : G} :
    g ∈ squareCommutator G ↔ ∃ x : G, ∃ y ∈ commutator G, g = x ^ 2 * y := Iff.rfl

/-- Every square $x^2$ lies in `Group.squareCommutator G`. -/
theorem pow_two_mem_squareCommutator {G : Type*} [Group G] (x : G) :
    x ^ 2 ∈ squareCommutator G :=
  ⟨x, 1, Subgroup.one_mem _, by simp⟩

/-- The commutator subgroup $[G, G]$ is contained in `Group.squareCommutator G`. -/
theorem commutator_le_squareCommutator (G : Type*) [Group G] :
    commutator G ≤ squareCommutator G :=
  fun y hy ↦ ⟨1, y, hy, by simp⟩

/-- Every group homomorphism maps `Group.squareCommutator G` into `Group.squareCommutator H`. -/
theorem map_squareCommutator_le {G H : Type*} [Group G] [Group H] (f : G →* H) :
    (squareCommutator G).map f ≤ squareCommutator H := by
  rintro _ ⟨_, ⟨x, y, hy, rfl⟩, rfl⟩
  have hfy : f y ∈ commutator H := by
    have hmap : (commutator G).map f ≤ commutator H := by
      rw [commutator_def, Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    exact hmap ⟨y, hy, rfl⟩
  exact ⟨f x, f y, hfy, by simp⟩

/-- `Group.squareCommutator G` is a characteristic subgroup of $G$. -/
theorem squareCommutator_characteristic (G : Type*) [Group G] :
    (squareCommutator G).Characteristic := by
  rw [Subgroup.characteristic_iff_map_eq]
  intro ϕ
  refine le_antisymm (map_squareCommutator_le ϕ.toMonoidHom) ?_
  have hback := Subgroup.map_mono (f := ϕ.toMonoidHom)
    (map_squareCommutator_le ϕ.symm.toMonoidHom)
  simpa [Subgroup.map_map, ← MulEquiv.toMonoidHom_trans] using hback

/-- `Group.squareCommutator G` is a normal subgroup of $G$. -/
theorem squareCommutator_normal (G : Type*) [Group G] :
    (squareCommutator G).Normal :=
  ⟨fun n hn g ↦ map_squareCommutator_le (MulAut.conj g).toMonoidHom ⟨n, hn, rfl⟩⟩

end SquareCommutator

end Group

namespace FreeGroup

/-- Every commutator element in `FreeGroup α` has zero exponent sum in each generator
$i \in \alpha$. -/
theorem expSum_eq_zero_of_mem_commutator {α : Type*} [DecidableEq α] (i : α) {y : FreeGroup α}
    (hy : y ∈ commutator (FreeGroup α)) : (expSum y).toAdd i = 0 := by
  have hker : y ∈ (expSum (ι := α)).ker := (ker_expSum (ι := α)).symm ▸ hy
  simp [MonoidHom.mem_ker.mp hker]

/-- Every element of `Group.squareCommutator (FreeGroup α)` has even exponent sum in each generator
$i \in \alpha$. -/
theorem even_expSum_of_mem_squareCommutator {α : Type*} [DecidableEq α] (i : α)
    {w : FreeGroup α} (hw : w ∈ Group.squareCommutator (FreeGroup α)) :
    Even ((expSum w).toAdd i) := by
  obtain ⟨x, y, hy, rfl⟩ := Group.mem_squareCommutator_iff.mp hw
  simp only [_root_.map_mul, _root_.map_pow, toAdd_mul, toAdd_pow, Pi.add_apply, Pi.smul_apply]
  rw [expSum_eq_zero_of_mem_commutator i hy, add_zero]
  exact ⟨(expSum x).toAdd i, by ring⟩

end FreeGroup

namespace FreeGroupBasis

/-- Relative to any free basis `b : FreeGroupBasis ι G`, every element of
`Group.squareCommutator G` has even $b_i$-exponent sum for each $i \in \iota$. -/
theorem even_expSum_of_mem_squareCommutator {G : Type*} [Group G] {ι : Type*} [DecidableEq ι]
    (b : FreeGroupBasis ι G) (i : ι) {g : G} (hg : g ∈ Group.squareCommutator G) :
    Even ((FreeGroup.expSum (b.repr g)).toAdd i) :=
  FreeGroup.even_expSum_of_mem_squareCommutator i
    (Group.map_squareCommutator_le b.repr.toMonoidHom ⟨g, hg, rfl⟩)

end FreeGroupBasis

/-! ### 2. Zieschang Power Products and Commutator Products -/

namespace FreeGroup

/-- Zieschang's standard $k$-th power product $x_0^k x_1^k \cdots x_{r-1}^k$ in
`FreeGroup (Fin r)`. -/
def powerProduct (r k : ℕ) : FreeGroup (Fin r) :=
  ((List.finRange r).map fun i ↦ (FreeGroup.of i) ^ k).prod

/-- Definitional formula for `FreeGroup.powerProduct`. -/
theorem powerProduct_def (r k : ℕ) :
    powerProduct r k = ((List.finRange r).map fun i ↦ (FreeGroup.of i) ^ k).prod := by
  rw [powerProduct]

/-- Zieschang's standard genus-$n$ commutator product
$[x_0, x_1][x_2, x_3] \cdots [x_{2n-2}, x_{2n-1}]$ in `FreeGroup (Fin (2 * n))`. -/
def commutatorProduct (n : ℕ) : FreeGroup (Fin (2 * n)) :=
  ((List.finRange n).map fun j ↦
    ⁅FreeGroup.of (⟨2 * j.val, by omega⟩ : Fin (2 * n)),
      FreeGroup.of (⟨2 * j.val + 1, by omega⟩ : Fin (2 * n))⁆).prod

/-- Definitional formula for `FreeGroup.commutatorProduct`. -/
theorem commutatorProduct_def (n : ℕ) :
    commutatorProduct n = ((List.finRange n).map fun j ↦
      ⁅FreeGroup.of (⟨2 * j.val, by omega⟩ : Fin (2 * n)),
        FreeGroup.of (⟨2 * j.val + 1, by omega⟩ : Fin (2 * n))⁆).prod := by
  rw [commutatorProduct]

/-- The square product `FreeGroup.powerProduct r 2` belongs to `Group.squareCommutator`. -/
theorem powerProduct_two_mem_squareCommutator (r : ℕ) :
    powerProduct r 2 ∈ Group.squareCommutator (FreeGroup (Fin r)) := by
  rw [powerProduct_def]
  refine Subgroup.list_prod_mem _ ?_
  intro x hx
  rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
  exact Group.pow_two_mem_squareCommutator (FreeGroup.of i)

/-- The commutator product `FreeGroup.commutatorProduct n` belongs to `commutator`. -/
theorem commutatorProduct_mem_commutator (n : ℕ) :
    commutatorProduct n ∈ commutator (FreeGroup (Fin (2 * n))) := by
  rw [commutatorProduct_def]
  refine Subgroup.list_prod_mem _ ?_
  intro x hx
  rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

end FreeGroup

namespace FreeGroupBasis

/-- Basis-relative $k$-th power product $b_0^k b_1^k \cdots b_{r-1}^k$ for a rank-$r$ free basis
`b : FreeGroupBasis (Fin r) G`. -/
noncomputable def powerProduct {G : Type*} [Group G] {r : ℕ}
    (b : FreeGroupBasis (Fin r) G) (k : ℕ) : G :=
  b.repr.symm (FreeGroup.powerProduct r k)

/-- Definitional formula for `FreeGroupBasis.powerProduct`. -/
theorem powerProduct_def {G : Type*} [Group G] {r : ℕ}
    (b : FreeGroupBasis (Fin r) G) (k : ℕ) :
    b.powerProduct k = b.repr.symm (FreeGroup.powerProduct r k) := by
  rw [powerProduct]

/-- Basis-relative commutator product $[b_0, b_1][b_2, b_3] \cdots [b_{2n-2}, b_{2n-1}]$ for a
rank-$2n$ free basis `b : FreeGroupBasis (Fin (2 * n)) G`. -/
noncomputable def commutatorProduct {G : Type*} [Group G] {n : ℕ}
    (b : FreeGroupBasis (Fin (2 * n)) G) : G :=
  b.repr.symm (FreeGroup.commutatorProduct n)

/-- Definitional formula for `FreeGroupBasis.commutatorProduct`. -/
theorem commutatorProduct_def {G : Type*} [Group G] {n : ℕ}
    (b : FreeGroupBasis (Fin (2 * n)) G) :
    b.commutatorProduct = b.repr.symm (FreeGroup.commutatorProduct n) := by
  rw [commutatorProduct]

/-- The basis-relative square product `b.powerProduct 2` lies in `Group.squareCommutator G`. -/
theorem powerProduct_two_mem_squareCommutator {G : Type*} [Group G] {r : ℕ}
    (b : FreeGroupBasis (Fin r) G) :
    b.powerProduct 2 ∈ Group.squareCommutator G :=
  Group.map_squareCommutator_le b.repr.symm.toMonoidHom
    ⟨_, FreeGroup.powerProduct_two_mem_squareCommutator r, rfl⟩

/-- The basis-relative commutator product `b.commutatorProduct` lies in `commutator G`. -/
theorem commutatorProduct_mem_commutator {G : Type*} [Group G] {n : ℕ}
    (b : FreeGroupBasis (Fin (2 * n)) G) :
    b.commutatorProduct ∈ commutator G := by
  have hmap : (commutator (FreeGroup (Fin (2 * n)))).map b.repr.symm.toMonoidHom ≤
      commutator G := by
    rw [commutator_def, Subgroup.map_commutator]
    exact Subgroup.commutator_mono le_top le_top
  exact hmap ⟨_, FreeGroup.commutatorProduct_mem_commutator n, rfl⟩

end FreeGroupBasis

/-! ### 3. Zieschang's Proper-Retract Exclusion and Test-Element Theorems -/

section ZieschangMagnusProofs

open TauCeti TauCeti.WordSeries

private noncomputable def abMat (R₀ : Type*) [Ring R₀] {a b : ℕ}
    (f : FreeGroup (Fin a) →* FreeGroup (Fin b)) : Matrix (Fin b) (Fin a) R₀ :=
  Matrix.of fun i j ↦ ((FreeGroup.expSum (f (FreeGroup.of j))).toAdd i : R₀)

private lemma abMat_comp (R₀ : Type*) [CommRing R₀] {a b c : ℕ}
    (g : FreeGroup (Fin b) →* FreeGroup (Fin c))
    (f : FreeGroup (Fin a) →* FreeGroup (Fin b)) :
    abMat R₀ (g.comp f) = abMat R₀ g * abMat R₀ f := by
  ext i j
  simp only [abMat, Matrix.of_apply, MonoidHom.comp_apply, Matrix.mul_apply]
  have hexp : ∀ x : FreeGroup (Fin b),
      (FreeGroup.expSum (g x)).toAdd i =
        ∑ k : Fin b, (FreeGroup.expSum (g (FreeGroup.of k))).toAdd i *
          (FreeGroup.expSum x).toAdd k := by
    intro x
    induction x using FreeGroup.induction_on with
    | one => simp
    | of d =>
      rw [Finset.sum_eq_single d]
      · simp
      · intro k _ hkd; simp [Pi.single_eq_of_ne hkd]
      · intro hd; exact (hd (Finset.mem_univ d)).elim
    | inv_of d ih =>
      simp only [_root_.map_inv, toAdd_inv, Pi.neg_apply, ih, ← Finset.sum_neg_distrib, mul_neg]
    | mul x y ihx ihy =>
      simp only [_root_.map_mul, toAdd_mul, Pi.add_apply, ihx, ihy, ← Finset.sum_add_distrib,
        mul_add]
  rw [hexp (f (FreeGroup.of j))]
  push_cast
  rfl

private lemma abMat_id (R₀ : Type*) [Ring R₀] (r : ℕ) :
    abMat R₀ (MonoidHom.id (FreeGroup (Fin r))) = 1 := by
  ext i j
  dsimp only [abMat, Matrix.of_apply, MonoidHom.id_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma exists_left_kernel_of_isProperRetract (K : Type*) [Field K] {r : ℕ}
    {R : Subgroup (FreeGroup (Fin r))} (hR : R.IsProperRetract) :
    ∃ (ρ : FreeGroup (Fin r) →* FreeGroup (Fin r)) (c : Fin r → K),
      ρ.range = R ∧ (∀ x ∈ R, ρ x = x) ∧ c ≠ 0 ∧
        ∀ j : Fin r, ∑ i : Fin r, c i * abMat K ρ i j = 0 := by
  obtain ⟨hRet, hR_ne_top⟩ := Subgroup.isProperRetract_iff.mp hR
  obtain ⟨ρ, hρ_range, hρ_fix⟩ := Subgroup.isRetract_iff_exists_end.mp hRet
  let bR := IsFreeGroup.basis R
  let f : FreeGroup (Fin r) →* R :=
    (MulEquiv.subgroupCongr hρ_range).toMonoidHom.comp ρ.rangeRestrict
  have hf : Function.Surjective f :=
    (MulEquiv.subgroupCongr hρ_range).surjective.comp ρ.rangeRestrict_surjective
  have hfin : Finite (IsFreeGroup.Generators R) := bR.finite_of_surjective hf
  have hcard_le : Nat.card (IsFreeGroup.Generators R) ≤ r := by
    simpa using bR.card_le_of_surjective hf
  have hcard_ne : Nat.card (IsFreeGroup.Generators R) ≠ r := by
    intro heq
    let eqv : IsFreeGroup.Generators R ≃ Fin r := Finite.equivFinOfCardEq heq
    let e : R ≃* FreeGroup (Fin r) :=
      (IsFreeGroup.toFreeGroup R).trans (FreeGroup.freeGroupCongr eqv)
    exact hR_ne_top (hRet.eq_top_of_mulEquiv e)
  have hm_lt : Nat.card (IsFreeGroup.Generators R) < r := lt_of_le_of_ne hcard_le hcard_ne
  set m := Nat.card (IsFreeGroup.Generators R)
  let eqv : IsFreeGroup.Generators R ≃ Fin m := Finite.equivFinOfCardEq rfl
  let e : R ≃* FreeGroup (Fin m) :=
    (IsFreeGroup.toFreeGroup R).trans (FreeGroup.freeGroupCongr eqv)
  let θ : FreeGroup (Fin r) →* FreeGroup (Fin m) := e.toMonoidHom.comp f
  let ψ : FreeGroup (Fin m) →* FreeGroup (Fin r) := R.subtype.comp e.symm.toMonoidHom
  have hρ_fac : ρ = ψ.comp θ := by ext x; simp [ψ, θ, f]
  let L : (Fin r → K) →ₗ[K] (Fin m → K) :=
    { toFun := fun c k ↦ ∑ i : Fin r, c i * abMat K ψ i k
      map_add' := fun c₁ c₂ ↦ by ext k; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun s c ↦ by ext k; simp [smul_eq_mul, mul_assoc, Finset.mul_sum] }
  have hnot_inj : ¬ Function.Injective L := by
    intro hinj
    have hfr := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi, Fintype.card_fin] at hfr; omega
  rw [injective_iff_map_eq_zero, not_forall] at hnot_inj
  obtain ⟨c, hc⟩ := hnot_inj; rw [not_imp] at hc
  refine ⟨ρ, c, hρ_range, hρ_fix, hc.2, fun j ↦ ?_⟩
  calc ∑ i : Fin r, c i * abMat K ρ i j
      = ∑ i : Fin r, c i * (abMat K ψ * abMat K θ) i j := by rw [hρ_fac, abMat_comp]
    _ = ∑ i : Fin r, c i * ∑ k : Fin m, abMat K ψ i k * abMat K θ k j := by simp [Matrix.mul_apply]
    _ = ∑ k : Fin m, (∑ i : Fin r, c i * abMat K ψ i k) * abMat K θ k j := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    _ = 0 := Finset.sum_eq_zero fun k _ ↦ by
        have hk0 : ∑ i : Fin r, c i * abMat K ψ i k = 0 := congrFun hc.1 k
        rw [hk0, zero_mul]

private noncomputable abbrev magnusSeries {ι R₀ : Type*} [Ring R₀] (w : FreeGroup ι) :
    WordSeries ι R₀ :=
  (((FreeGroup.magnusHom R₀ w : magnusUnitSubgroup ι R₀) : (WordSeries ι R₀)ˣ) : WordSeries ι R₀)

private lemma magnusSeries_one {ι R₀ : Type*} [Ring R₀] :
    magnusSeries (ι := ι) (R₀ := R₀) 1 = 1 := by simp [magnusSeries]

private lemma magnusSeries_mul {ι R₀ : Type*} [Ring R₀] (u v : FreeGroup ι) :
    magnusSeries (R₀ := R₀) (u * v) = magnusSeries (R₀ := R₀) u * magnusSeries (R₀ := R₀) v := by
  simp [magnusSeries]

private lemma magnusSeries_pow {ι R₀ : Type*} [Ring R₀] (u : FreeGroup ι) (k : ℕ) :
    magnusSeries (R₀ := R₀) (u ^ k) = (magnusSeries (R₀ := R₀) u) ^ k := by simp [magnusSeries]

private lemma magnusSeries_list_prod {ι R₀ : Type*} [Ring R₀] (l : List (FreeGroup ι)) :
    magnusSeries (R₀ := R₀) l.prod = (l.map (magnusSeries (R₀ := R₀))).prod := by
  induction l with
  | nil => simp [magnusSeries_one]
  | cons a l ih => simp [magnusSeries_mul, ih]

private lemma coeff_one_magnusSeries {ι R₀ : Type*} [Ring R₀] (w : FreeGroup ι) :
    coeff (1 : FreeMonoid ι) (magnusSeries (R₀ := R₀) w) = 1 := by
  rw [← constantCoeff_apply]; exact constantCoeff_coe_magnusUnitSubgroup (FreeGroup.magnusHom R₀ w)

private lemma coeff_sub_series {ι R₀ : Type*} [AddCommGroup R₀] (w : FreeMonoid ι)
    (f g : WordSeries ι R₀) : coeff w (f - g) = coeff w f - coeff w g := by
  rw [sub_eq_add_neg, coeff_add, coeff_neg, sub_eq_add_neg]

private lemma coeff_sum_series {ι R₀ α : Type*} [Semiring R₀] (w : FreeMonoid ι) (s : Finset α)
    (f : α → WordSeries ι R₀) :
    coeff w (∑ x ∈ s, f x) = ∑ x ∈ s, coeff w (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma coeff_of_mul {ι R₀ : Type*} [Semiring R₀] (a : ι) (f g : WordSeries ι R₀) :
    coeff (FreeMonoid.of a) (f * g) =
      coeff 1 f * coeff (FreeMonoid.of a) g + coeff (FreeMonoid.of a) f * coeff 1 g := by
  rw [coeff_mul, FreeMonoid.sum_mulAntidiagonal, FreeMonoid.toList_of, List.length_singleton,
    Finset.sum_range_succ, Finset.sum_range_one]; simp

private lemma coeff_of_mul_of_mul {ι R₀ : Type*} [Semiring R₀] (a b : ι)
    (f g : WordSeries ι R₀) :
    coeff (FreeMonoid.of a * FreeMonoid.of b) (f * g) =
      coeff 1 f * coeff (FreeMonoid.of a * FreeMonoid.of b) g +
      coeff (FreeMonoid.of a) f * coeff (FreeMonoid.of b) g +
      coeff (FreeMonoid.of a * FreeMonoid.of b) f * coeff 1 g := by
  rw [coeff_mul, FreeMonoid.sum_mulAntidiagonal, FreeMonoid.toList_mul, FreeMonoid.toList_of,
    FreeMonoid.toList_of, List.singleton_append, List.length_cons, List.length_singleton,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [FreeMonoid.ofList_cons, add_assoc]

private lemma coeff_of_magnusSeries {ι R₀ : Type*} [DecidableEq ι] [Ring R₀] (a : ι)
    (w : FreeGroup ι) :
    coeff (FreeMonoid.of a) (magnusSeries (R₀ := R₀) w) =
      ((FreeGroup.expSum w).toAdd a : R₀) := by
  have hof : ∀ b : ι, coeff (FreeMonoid.of a) (magnusSeries (R₀ := R₀) (FreeGroup.of b)) =
      ((FreeGroup.expSum (FreeGroup.of b)).toAdd a : R₀) := by
    intro b; classical
    simp only [magnusSeries, FreeGroup.magnusHom_of, coe_magnusElemUnit, coeff_add, coeff_one,
      coeff_X, FreeGroup.expSum_of, toAdd_ofAdd]
    by_cases hba : b = a
    · subst hba; simp
    · have hne : FreeMonoid.of a ≠ FreeMonoid.of b :=
        fun h ↦ hba (FreeMonoid.of_injective h).symm
      simp [Pi.single_eq_of_ne (Ne.symm hba), hne]
  induction w using FreeGroup.induction_on with
  | one => classical rw [magnusSeries_one]; simp
  | of b => exact hof b
  | inv_of b =>
    have hmul : coeff (FreeMonoid.of a)
        (magnusSeries (R₀ := R₀) (FreeGroup.of b) *
          magnusSeries (R₀ := R₀) (FreeGroup.of b)⁻¹) = 0 := by
      rw [← magnusSeries_mul, mul_inv_cancel, magnusSeries_one]
      classical simp
    rw [coeff_of_mul, coeff_one_magnusSeries, coeff_one_magnusSeries, one_mul, mul_one,
      add_comm, hof b] at hmul
    simp only [_root_.map_inv, toAdd_inv, Pi.neg_apply, Int.cast_neg]
    exact eq_neg_of_add_eq_zero_right hmul
  | mul u v ihu ihv =>
    rw [magnusSeries_mul, coeff_of_mul, coeff_one_magnusSeries, coeff_one_magnusSeries,
      one_mul, mul_one, ihu, ihv]
    simp only [_root_.map_mul, toAdd_mul, Pi.add_apply, Int.cast_add, add_comm]

private lemma coeff_magnusSeries_commutator_degree_two {ι R₀ : Type*} [CommRing R₀]
    (u v : FreeGroup ι) :
    (∀ a : ι, coeff (FreeMonoid.of a) (magnusSeries (R₀ := R₀) ⁅u, v⁆) = 0) ∧
    (∀ a b : ι, coeff (FreeMonoid.of a * FreeMonoid.of b) (magnusSeries (R₀ := R₀) ⁅u, v⁆) =
      coeff (FreeMonoid.of a) (magnusSeries (R₀ := R₀) u) *
        coeff (FreeMonoid.of b) (magnusSeries (R₀ := R₀) v) -
      coeff (FreeMonoid.of a) (magnusSeries (R₀ := R₀) v) *
        coeff (FreeMonoid.of b) (magnusSeries (R₀ := R₀) u)) := by
  have hrel : ⁅u, v⁆ * (v * u) = u * v := by simp only [commutatorElement_def]; group
  have hser := congrArg (magnusSeries (R₀ := R₀)) hrel
  rw [magnusSeries_mul, magnusSeries_mul, magnusSeries_mul] at hser
  have h1c := coeff_one_magnusSeries (R₀ := R₀) ⁅u, v⁆
  have h1u := coeff_one_magnusSeries (R₀ := R₀) u
  have h1v := coeff_one_magnusSeries (R₀ := R₀) v
  have h1vu :
      coeff (1 : FreeMonoid ι) (magnusSeries (R₀ := R₀) v * magnusSeries (R₀ := R₀) u) = 1 := by
    rw [← magnusSeries_mul]; exact coeff_one_magnusSeries (v * u)
  have hdeg1 : ∀ a : ι, coeff (FreeMonoid.of a) (magnusSeries (R₀ := R₀) ⁅u, v⁆) = 0 := fun a ↦ by
    have h := congrArg (coeff (FreeMonoid.of a)) hser
    rw [coeff_of_mul, coeff_of_mul, coeff_of_mul, h1c, h1u, h1v, h1vu] at h; linear_combination h
  refine ⟨hdeg1, fun a b ↦ ?_⟩
  have h := congrArg (coeff (FreeMonoid.of a * FreeMonoid.of b)) hser
  rw [coeff_of_mul_of_mul, coeff_of_mul_of_mul, coeff_of_mul_of_mul,
    h1c, h1u, h1v, h1vu, hdeg1 a] at h; linear_combination h

private lemma coeff_list_prod_degree_two {ι R₀ : Type*} [CommRing R₀]
    (cs : List (WordSeries ι R₀))
    (h1 : ∀ c ∈ cs, coeff (1 : FreeMonoid ι) c = 1)
    (hdeg1 : ∀ c ∈ cs, ∀ a : ι, coeff (FreeMonoid.of a) c = 0) :
    coeff (1 : FreeMonoid ι) cs.prod = 1 ∧
    (∀ a : ι, coeff (FreeMonoid.of a) cs.prod = 0) ∧
    (∀ a b : ι, coeff (FreeMonoid.of a * FreeMonoid.of b) cs.prod =
      (cs.map (coeff (FreeMonoid.of a * FreeMonoid.of b))).sum) := by
  induction cs with
  | nil =>
    classical
    refine ⟨by simp, fun a ↦ by simp, fun a b ↦ ?_⟩
    simp only [List.prod_nil, List.map_nil, List.sum_nil, coeff_one, ite_eq_right_iff]
    intro h12
    have hlen := congrArg (fun w : FreeMonoid ι ↦ w.toList.length) h12
    simp at hlen
  | cons c cs ih =>
    obtain ⟨ih1, ihdeg1, ihdeg2⟩ := ih
      (fun x hx ↦ h1 x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ hdeg1 x (List.mem_cons_of_mem _ hx))
    have hc1 := h1 c List.mem_cons_self
    have hcdeg1 := hdeg1 c List.mem_cons_self
    refine ⟨?_, ?_, ?_⟩
    · rw [List.prod_cons, ← constantCoeff_apply, map_mul, constantCoeff_apply, constantCoeff_apply,
        hc1, ih1, mul_one]
    · intro a
      rw [List.prod_cons, coeff_of_mul, hc1, ih1, hcdeg1 a, ihdeg1 a, one_mul, mul_one, add_zero]
    · intro a b
      rw [List.prod_cons, List.map_cons, List.sum_cons, coeff_of_mul_of_mul, hc1, ih1,
        hcdeg1 a, zero_mul, add_zero, one_mul, mul_one, ihdeg2 a b, add_comm]

private def sympPartner {n : ℕ} (p : Fin (2 * n)) : Fin (2 * n) :=
  ⟨2 * (p.val / 2) + (1 - p.val % 2), by have := p.isLt; omega⟩

private def sympJ (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℚ :=
  Matrix.of fun p q ↦
    if p.val / 2 = q.val / 2 then
      if p.val % 2 = 0 ∧ q.val % 2 = 1 then 1
      else if p.val % 2 = 1 ∧ q.val % 2 = 0 then -1
      else 0
    else 0

private lemma sympJ_eq_zero_of_ne_partner {n : ℕ} {p q : Fin (2 * n)} (h : q ≠ sympPartner p) :
    sympJ n p q = 0 := by
  have hp2 := p.isLt; have hq2 := q.isLt
  dsimp only [sympJ, Matrix.of_apply]
  split_ifs with hdiv hev hodd
  · exfalso; apply h; ext; dsimp only [sympPartner]; omega
  · exfalso; apply h; ext; dsimp only [sympPartner]; omega
  · rfl
  · rfl

private lemma sympJ_mul_neg_sympJ (n : ℕ) : sympJ n * (-sympJ n) = 1 := by
  ext p r
  have hp2 := p.isLt; have hr2 := r.isLt
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (sympPartner p)]
  · split_ifs with hpr
    · subst hpr
      by_cases hp : p.val % 2 = 0
      · have h1 : (2 * (p.val / 2) + (1 - 0)) / 2 = p.val / 2 := by omega
        have h2 : (2 * (p.val / 2) + (1 - 0)) % 2 = 1 := by omega
        dsimp only [sympJ, Matrix.of_apply, sympPartner]
        simp only [hp, h1, h2, ↓reduceIte, zero_ne_one, and_self, and_false]; norm_num
      · have hp1 : p.val % 2 = 1 := by omega
        have h1 : (2 * (p.val / 2) + (1 - 1)) / 2 = p.val / 2 := by omega
        have h2 : (2 * (p.val / 2) + (1 - 1)) % 2 = 0 := by omega
        dsimp only [sympJ, Matrix.of_apply, sympPartner]
        simp only [hp1, h1, h2, ↓reduceIte, zero_ne_one, and_self, and_false]; norm_num
    · have h0 : sympJ n (sympPartner p) r = 0 := by
        apply sympJ_eq_zero_of_ne_partner
        intro heq; apply hpr; ext
        have := congrArg Fin.val heq; dsimp only [sympPartner] at this; omega
      rw [h0, neg_zero, mul_zero]
  · intro q _ hqp; rw [sympJ_eq_zero_of_ne_partner hqp, zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma det_sympJ_ne_zero (n : ℕ) : (sympJ n).det ≠ 0 := by
  intro h0
  have hdet := congrArg Matrix.det (sympJ_mul_neg_sympJ n)
  rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at hdet
  exact zero_ne_one hdet

private lemma mul_sympJ_mul_transpose_eq (n : ℕ) (M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℚ)
    (a b : Fin (2 * n)) :
    (M * sympJ n * Mᵀ) a b =
      ∑ j : Fin n,
        (M a ⟨2 * j.val, by omega⟩ * M b ⟨2 * j.val + 1, by omega⟩ -
          M a ⟨2 * j.val + 1, by omega⟩ * M b ⟨2 * j.val, by omega⟩) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have hpair : ∀ p : Fin (2 * n),
      (∑ j : Fin (2 * n), M a j * sympJ n j p) * M b p =
        M a (sympPartner p) * sympJ n (sympPartner p) p * M b p := by
    intro p; congr 1
    rw [Finset.sum_eq_single (sympPartner p)]
    · intro j _ hjp
      have hne : p ≠ sympPartner j := fun h ↦ hjp (Fin.ext (by
        have := congrArg Fin.val h; dsimp only [sympPartner] at this ⊢
        have := p.isLt; have := j.isLt; omega))
      rw [sympJ_eq_zero_of_ne_partner hne, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  conv_lhs => arg 2; ext p; rw [hpair p]
  rw [Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range]
  have hsum2 : ∀ m : ℕ, m ≤ n →
      ∑ i ∈ Finset.range (2 * m),
        (if h : i < 2 * n then
          M a (sympPartner ⟨i, h⟩) * sympJ n (sympPartner ⟨i, h⟩) ⟨i, h⟩ * M b ⟨i, h⟩
        else 0) =
      ∑ j ∈ Finset.range m,
        (if hj : j < n then
          M a ⟨2 * j, by omega⟩ * M b ⟨2 * j + 1, by omega⟩ -
            M a ⟨2 * j + 1, by omega⟩ * M b ⟨2 * j, by omega⟩
        else 0) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih (by omega), Finset.sum_range_succ]
      have h1 : 2 * m < 2 * n := by omega
      have h2 : 2 * m + 1 < 2 * n := by omega
      have hmn : m < n := by omega
      simp only [h1, h2, hmn, ↓reduceDIte]
      have heq1 : sympPartner ⟨2 * m, h1⟩ = ⟨2 * m + 1, h2⟩ :=
        Fin.ext (by dsimp [sympPartner]; omega)
      have heq2 : sympPartner ⟨2 * m + 1, h2⟩ = ⟨2 * m, h1⟩ :=
        Fin.ext (by dsimp [sympPartner]; omega)
      rw [heq1, heq2]
      have hd : (2 * m + 1) / 2 = (2 * m) / 2 := by omega
      have hm1 : (2 * m + 1) % 2 = 1 := by omega
      have hm2 : (2 * m) % 2 = 0 := by omega
      have hJ1 : sympJ n ⟨2 * m + 1, h2⟩ ⟨2 * m, h1⟩ = -1 := by
        dsimp only [sympJ, Matrix.of_apply]
        simp only [hd, hm1, hm2, ↓reduceIte, zero_ne_one, one_ne_zero, and_self]
      have hJ2 : sympJ n ⟨2 * m, h1⟩ ⟨2 * m + 1, h2⟩ = 1 := by
        dsimp only [sympJ, Matrix.of_apply]
        simp only [hd.symm, hm1, hm2, ↓reduceIte, and_self]
      rw [hJ1, hJ2]; ring
  exact hsum2 n (le_refl n)

private lemma sum_finRange_map {n : ℕ} {R₀ : Type*} [AddCommMonoid R₀] (g : Fin n → R₀) :
    ((List.finRange n).map g).sum = ∑ j : Fin n, g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    congr 1

private lemma coeff_commutatorProduct_degree_two (n : ℕ)
    (f : FreeGroup (Fin (2 * n)) →* FreeGroup (Fin (2 * n))) (a b : Fin (2 * n)) :
    coeff (FreeMonoid.of a * FreeMonoid.of b)
      (magnusSeries (R₀ := ℚ) (f (FreeGroup.commutatorProduct n))) =
      ((abMat ℚ f) * sympJ n * (abMat ℚ f)ᵀ) a b := by
  rw [FreeGroup.commutatorProduct_def, map_list_prod, magnusSeries_list_prod]
  let l := (List.finRange n).map fun j ↦
    ⁅f (FreeGroup.of ⟨2 * j.val, by omega⟩), f (FreeGroup.of ⟨2 * j.val + 1, by omega⟩)⁆
  have hl_eq : ((List.finRange n).map fun j ↦
      ⁅FreeGroup.of (⟨2 * j.val, by omega⟩ : Fin (2 * n)),
        FreeGroup.of (⟨2 * j.val + 1, by omega⟩ : Fin (2 * n))⁆).map f = l := by
    simp [l, List.map_map, Function.comp_def]
  rw [hl_eq]
  obtain ⟨_, _, hdeg2⟩ := coeff_list_prod_degree_two (l.map (magnusSeries (R₀ := ℚ)))
    (by
      intro c hc
      rcases List.mem_map.mp hc with ⟨x, _, rfl⟩
      exact coeff_one_magnusSeries x)
    (by
      intro c hc a'
      rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩
      rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
      exact (coeff_magnusSeries_commutator_degree_two _ _).1 a')
  rw [hdeg2 a b, mul_sympJ_mul_transpose_eq]
  simp only [l, List.map_map, Function.comp_def, sum_finRange_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(coeff_magnusSeries_commutator_degree_two _ _).2 a b,
    coeff_of_magnusSeries, coeff_of_magnusSeries, coeff_of_magnusSeries, coeff_of_magnusSeries]
  rfl

private abbrev wordLen {ι : Type*} (w : FreeMonoid ι) : ℕ := w.toList.length

private lemma coeff_mul_eq_zero_of_vanish_lt {ι R₀ : Type*} [Semiring R₀] {f g : WordSeries ι R₀}
    {a b : ℕ} (hf : ∀ u, wordLen u < a → coeff u f = 0)
    (hg : ∀ v, wordLen v < b → coeff v g = 0) {w : FreeMonoid ι} (hw : wordLen w < a + b) :
    coeff w (f * g) = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hlen : wordLen p.1 + wordLen p.2 = wordLen w := by
    simpa [wordLen] using
      congrArg (fun u : FreeMonoid ι ↦ u.toList.length) (Finset.mem_mulAntidiagonal.mp hp)
  by_cases hp1 : wordLen p.1 < a
  · rw [hf p.1 hp1, zero_mul]
  · rw [hg p.2 (by omega), mul_zero]

private lemma coeff_pow_eq_zero_of_constantCoeff_eq_zero {ι R₀ : Type*} [Semiring R₀]
    {Z : WordSeries ι R₀} (hZ : coeff (1 : FreeMonoid ι) Z = 0) :
    ∀ (t : ℕ) (w : FreeMonoid ι), wordLen w < t → coeff w (Z ^ t) = 0
  | 0, w, hw => by simp at hw
  | t + 1, w, hw => by
    rw [pow_succ]
    refine coeff_mul_eq_zero_of_vanish_lt (a := t) (b := 1)
      (coeff_pow_eq_zero_of_constantCoeff_eq_zero hZ t) (fun v hv ↦ ?_) (by omega)
    have hv1 : v = 1 :=
      FreeMonoid.ext (List.length_eq_zero_iff.mp (by dsimp only [wordLen] at hv; omega))
    subst hv1; exact hZ

private lemma coeff_add_pow_eq_pow_of_vanish_lt_two {ι R₀ : Type*} [Semiring R₀]
    {L H : WordSeries ι R₀} (hL : coeff (1 : FreeMonoid ι) L = 0)
    (hH : ∀ u, wordLen u < 2 → coeff u H = 0) :
    ∀ (d : ℕ) (w : FreeMonoid ι), wordLen w ≤ d → coeff w ((L + H) ^ d) = coeff w (L ^ d)
  | 0, w, hw => by simp
  | d + 1, w, hw => by
    have hLH0 : coeff (1 : FreeMonoid ι) (L + H) = 0 := by
      rw [coeff_add, hL, hH 1 (by simp [wordLen]), add_zero]
    rw [pow_succ, pow_succ, mul_add, coeff_add]
    have hHterm : coeff w ((L + H) ^ d * H) = 0 :=
      coeff_mul_eq_zero_of_vanish_lt (a := d) (b := 2)
        (coeff_pow_eq_zero_of_constantCoeff_eq_zero hLH0 d) hH (by omega)
    rw [hHterm, add_zero, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hlen : wordLen p.1 + wordLen p.2 = wordLen w := by
      simpa [wordLen] using
        congrArg (fun u : FreeMonoid ι ↦ u.toList.length) (Finset.mem_mulAntidiagonal.mp hp)
    rcases Nat.eq_zero_or_pos (wordLen p.2) with hp2 | hp2
    · have hp2_one : p.2 = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp hp2)
      rw [hp2_one, hL, mul_zero, mul_zero]
    · rw [coeff_add_pow_eq_pow_of_vanish_lt_two hL hH d p.1 (by omega)]

private lemma coeff_one_add_pow_eq {ι R₀ : Type*} [CommRing R₀] {Z : WordSeries ι R₀}
    (hZ : coeff (1 : FreeMonoid ι) Z = 0) {k q m : ℕ} (hq : 2 ≤ q)
    (hchoose_lt : ∀ t, 1 ≤ t → t < q → (k.choose t : R₀) = 0)
    (hchoose_eq : (k.choose q : R₀) = (m : R₀)) :
    coeff (1 : FreeMonoid ι) ((1 + Z) ^ k) = 1 ∧
    (∀ w, 1 ≤ wordLen w → wordLen w < q → coeff w ((1 + Z) ^ k) = 0) ∧
    (∀ w, wordLen w = q → coeff w ((1 + Z) ^ k) = (m : R₀) * coeff w (Z ^ q)) := by
  have hexp : (1 + Z) ^ k = ∑ t ∈ Finset.range (k + 1), (k.choose t : R₀) • Z ^ t := by
    rw [add_comm 1 Z, (Commute.one_right Z).add_pow]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [one_pow, mul_one, (Nat.cast_commute (k.choose t) (Z ^ t)).symm.eq,
      ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul R₀]
  have hterm0 : ∀ w, 1 ≤ wordLen w → coeff w ((k.choose 0 : R₀) • Z ^ 0) = 0 := by
    intro w hw1; classical
    have hw_ne1 : w ≠ 1 := fun h1 ↦ by simp [h1, wordLen] at hw1
    simp [hw_ne1]
  refine ⟨?_, ?_, ?_⟩
  · rw [hexp, coeff_sum_series, Finset.sum_eq_single 0]
    · simp
    · intro t _ ht0
      rw [coeff_smul, coeff_pow_eq_zero_of_constantCoeff_eq_zero hZ t 1 (by simp [wordLen]; omega),
        smul_zero]
    · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ k))).elim
  · intro w hw1 hwq
    rw [hexp, coeff_sum_series]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    by_cases ht0 : t = 0
    · subst ht0; exact hterm0 w hw1
    · rw [coeff_smul]
      by_cases htq : t < q
      · rw [hchoose_lt t (by omega) htq, zero_smul]
      · rw [coeff_pow_eq_zero_of_constantCoeff_eq_zero hZ t w (by omega), smul_zero]
  · intro w hwq
    by_cases hqk : q ≤ k
    · rw [hexp, coeff_sum_series, Finset.sum_eq_single q]
      · rw [coeff_smul, hchoose_eq, smul_eq_mul]
      · intro t _ htq
        by_cases ht0 : t = 0
        · subst ht0; exact hterm0 w (by omega)
        · rw [coeff_smul]
          by_cases ht_lt : t < q
          · rw [hchoose_lt t (by omega) ht_lt, zero_smul]
          · rw [coeff_pow_eq_zero_of_constantCoeff_eq_zero hZ t w (by omega), smul_zero]
      · intro hmem; exact (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hqk))).elim
    · have hm0 : (m : R₀) = 0 := by
        rw [← hchoose_eq, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      rw [hm0, zero_mul, hexp, coeff_sum_series]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have htk : t ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
      by_cases ht0 : t = 0
      · subst ht0; exact hterm0 w (by omega)
      · rw [coeff_smul, hchoose_lt t (by omega) (by omega), zero_smul]

private lemma coeff_prod_eq_sum_of_vanish_between {ι R₀ : Type*} [CommRing R₀]
    (fs : List (WordSeries ι R₀)) {q : ℕ} (hq : 2 ≤ q)
    (h1 : ∀ f ∈ fs, coeff (1 : FreeMonoid ι) f = 1)
    (hvan : ∀ f ∈ fs, ∀ u, 1 ≤ wordLen u → wordLen u < q → coeff u f = 0) :
    coeff (1 : FreeMonoid ι) fs.prod = 1 ∧
    (∀ u, 1 ≤ wordLen u → wordLen u < q → coeff u fs.prod = 0) ∧
    (∀ w, wordLen w = q → coeff w fs.prod = (fs.map (coeff w)).sum) := by
  induction fs with
  | nil =>
    classical
    refine ⟨by simp, fun u hu1 _ ↦ ?_, fun w hwq ↦ ?_⟩
    · have hu_ne1 : u ≠ 1 := fun h ↦ by simp [h, wordLen] at hu1
      simp [hu_ne1]
    · have hw_ne1 : w ≠ 1 := fun h ↦ by simp [h, wordLen] at hwq; omega
      simp [hw_ne1]
  | cons f fs ih =>
    obtain ⟨ih1, ihvan, ihsum⟩ := ih
      (fun g hg ↦ h1 g (List.mem_cons_of_mem _ hg))
      (fun g hg ↦ hvan g (List.mem_cons_of_mem _ hg))
    have hf1 := h1 f List.mem_cons_self
    have hfvan := hvan f List.mem_cons_self
    refine ⟨?_, ?_, ?_⟩
    · rw [List.prod_cons, ← constantCoeff_apply, map_mul, constantCoeff_apply, constantCoeff_apply,
        hf1, ih1, mul_one]
    · intro u hu1 huq
      rw [List.prod_cons, coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hlen : wordLen p.1 + wordLen p.2 = wordLen u := by
        simpa [wordLen] using
          congrArg (fun v : FreeMonoid ι ↦ v.toList.length) (Finset.mem_mulAntidiagonal.mp hp)
      rcases Nat.eq_zero_or_pos (wordLen p.1) with hp1 | hp1
      · rw [ihvan p.2 (by omega) (by omega), mul_zero]
      · rw [hfvan p.1 hp1 (by omega), zero_mul]
    · intro w hwq
      have hlen_w : w.toList.length = q := hwq
      have hq_eq : q = (q - 1) + 1 := by omega
      rw [List.prod_cons, List.map_cons, List.sum_cons, coeff_mul, FreeMonoid.sum_mulAntidiagonal,
        hlen_w, hq_eq, Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [List.take_zero, List.drop_zero, FreeMonoid.ofList_nil, FreeMonoid.ofList_toList,
        hf1, one_mul, ihsum w hwq]
      have hmid : ∑ x ∈ Finset.range (q - 1),
          coeff (FreeMonoid.ofList (w.toList.take (x + 1))) f *
            coeff (FreeMonoid.ofList (w.toList.drop (x + 1))) fs.prod = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hlt : x < q - 1 := Finset.mem_range.mp hx
        have hlen_take : wordLen (FreeMonoid.ofList (w.toList.take (x + 1))) = x + 1 := by
          simp [wordLen, hlen_w]; omega
        rw [hfvan _ (by omega) (by omega), zero_mul]
      rw [← hq_eq, ← hlen_w, List.take_length, List.drop_length, FreeMonoid.ofList_toList,
        FreeMonoid.ofList_nil, ih1, mul_one, hlen_w, hmid, zero_add]

private lemma coeff_X_mul_cons {ι R₀ : Type*} [DecidableEq ι] [Semiring R₀] (a b : ι) (l : List ι)
    (f : WordSeries ι R₀) :
    coeff (FreeMonoid.ofList (b :: l)) (WordSeries.X a * f) =
      if a = b then coeff (FreeMonoid.ofList l) f else 0 := by
  rw [coeff_mul, FreeMonoid.sum_mulAntidiagonal, FreeMonoid.toList_ofList, List.length_cons,
    Finset.sum_range_succ']
  have h0 : coeff (FreeMonoid.ofList ((b :: l).take 0)) (WordSeries.X a) *
      coeff (FreeMonoid.ofList ((b :: l).drop 0)) f = 0 := by
    simp [coeff_X]
  rw [h0, add_zero, Finset.sum_eq_single 0]
  · simp only [List.take_succ_cons, List.take_zero, FreeMonoid.ofList_singleton, coeff_X,
      List.drop_succ_cons, List.drop_zero]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : FreeMonoid.of b ≠ FreeMonoid.of a :=
        fun h ↦ hab (FreeMonoid.of_injective h).symm
      simp [hab, hne]
  · intro k hk hk0
    have hk_lt : k < l.length + 1 := Finset.mem_range.mp hk
    have hne : FreeMonoid.of b * FreeMonoid.ofList (l.take k) ≠ FreeMonoid.of a := by
      intro h
      have hlen : k + 1 = 1 := by
        simpa [FreeMonoid.toList_mul, FreeMonoid.toList_of,
          Nat.min_eq_left (Nat.lt_succ_iff.mp hk_lt)] using
          congrArg (fun u : FreeMonoid ι ↦ u.toList.length) h
      omega
    simp [coeff_X, hne]
  · intro hmem; exact (hmem (Finset.mem_range.mpr (Nat.zero_lt_succ l.length))).elim

private lemma coeff_ofList_ofFn_linearCombo_pow {r : ℕ} {R₀ : Type*} [CommRing R₀]
    (col : Fin r → R₀) :
    ∀ (q : ℕ) (w : Fin q → Fin r),
      coeff (FreeMonoid.ofList (List.ofFn w))
        ((∑ a : Fin r, (col a) • WordSeries.X a : WordSeries (Fin r) R₀) ^ q) =
        ∏ t : Fin q, col (w t)
  | 0, w => by simp
  | q + 1, w => by
    rw [List.ofFn_succ, pow_succ', Finset.sum_mul, coeff_sum_series, Fin.prod_univ_succ,
      Finset.sum_eq_single (w 0)]
    · rw [smul_mul_assoc, coeff_smul, coeff_X_mul_cons, ite_eq_left rfl, smul_eq_mul,
        coeff_ofList_ofFn_linearCombo_pow col q (fun t ↦ w t.succ)]
    · intro a _ ha0
      rw [smul_mul_assoc, coeff_smul, coeff_X_mul_cons, ite_eq_right ha0, smul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ (w 0))).elim

private lemma zmod_prime_pow_choose {p : ℕ} [Fact p.Prime] {e m : ℕ} (he : 1 ≤ e) :
    (∀ t, 1 ≤ t → t < p ^ e → (((p ^ e * m).choose t : ℕ) : ZMod p) = 0) ∧
    ((((p ^ e * m).choose (p ^ e) : ℕ) : ZMod p) = (m : ZMod p)) := by
  have hpoly : (Polynomial.X + 1 : Polynomial (ZMod p)) ^ (p ^ e) =
      Polynomial.X ^ (p ^ e) + 1 := by
    rw [add_pow_char_pow, one_pow]
  have hpow : (Polynomial.X + 1 : Polynomial (ZMod p)) ^ (p ^ e * m) =
      (Polynomial.X ^ (p ^ e) + 1) ^ m := by
    rw [pow_mul, hpoly]
  have hcoeff : ∀ t : ℕ, (((p ^ e * m).choose t : ℕ) : ZMod p) =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ZMod p) *
        (if p ^ e * j = t then (1 : ZMod p) else 0) := by
    intro t
    have h1 := congrArg (fun f : Polynomial (ZMod p) ↦ f.coeff t) hpow
    rw [Polynomial.coeff_X_add_one_pow, add_pow] at h1
    have hsum_coeff : ∀ (s : Finset ℕ) (g : ℕ → Polynomial (ZMod p)),
        (∑ j ∈ s, g j).coeff t = ∑ j ∈ s, (g j).coeff t := by
      intro s g; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha _ => simp [Finset.sum_insert ha]
    rw [h1, hsum_coeff]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, ← pow_mul, mul_comm (Polynomial.X ^ (p ^ e * j)),
      Polynomial.coeff_natCast_mul, Polynomial.coeff_X_pow]
    simp only [eq_comm]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ p ^ e := le_trans hp2 (Nat.le_self_pow (by omega) p)
  refine ⟨fun t ht1 htq ↦ ?_, ?_⟩
  · rw [hcoeff t]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : p ^ e * j ≠ t := by
      rcases eq_or_ne j 0 with rfl | hj0
      · omega
      · have hle : p ^ e ≤ p ^ e * j := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hj0)
        omega
    rw [ite_eq_right (fun h ↦ (hne h).elim), mul_zero]
  · rcases eq_or_ne m 0 with rfl | hm0
    · simp [Nat.choose_eq_zero_of_lt (by omega : 0 < p ^ e)]
    · rw [hcoeff (p ^ e), Finset.sum_eq_single 1]
      · simp
      · intro j _ hj1
        have hne : p ^ e * j ≠ p ^ e := by
          rcases eq_or_ne j 0 with rfl | hj0
          · omega
          · intro heq
            have h1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p ^ e) (heq.trans (mul_one _).symm)
            exact hj1 h1
        rw [ite_eq_right (fun h ↦ (hne h).elim), mul_zero]
      · intro hmem; exact (hmem (Finset.mem_range.mpr (by omega))).elim

private lemma zmod_pow_prime_pow_sub_one_eq_one {p : ℕ} [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    ∀ e : ℕ, 1 ≤ e → x ^ (p ^ e - 1) = 1
  | 0, he => by omega
  | 1, _ => by simpa using ZMod.pow_card_sub_one_eq_one hx
  | e + 2, _ => by
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
    have hpe1 : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ p hp1
    have hexp : p ^ (e + 2) - 1 = (p ^ (e + 1) - 1) * p + (p - 1) := by
      calc p ^ (e + 2) - 1
          = p ^ (e + 1) * p - 1 := by rw [pow_succ]
        _ = (p ^ (e + 1) - 1 + 1) * p - 1 := by rw [Nat.sub_add_cancel hpe1]
        _ = (p ^ (e + 1) - 1) * p + (p - 1) := by rw [add_mul, one_mul, Nat.add_sub_assoc hp1]
    rw [hexp, pow_add, pow_mul, zmod_pow_prime_pow_sub_one_eq_one hx (e + 1) (by omega),
      one_pow, one_mul, ZMod.pow_card_sub_one_eq_one hx]

private lemma coeff_powerProduct_degree_prime_pow {r k p e m : ℕ} [Fact p.Prime] (he : 1 ≤ e)
    (hkm : p ^ e * m = k) (f : FreeGroup (Fin r) →* FreeGroup (Fin r))
    (w : Fin (p ^ e) → Fin r) :
    coeff (FreeMonoid.ofList (List.ofFn w))
      (magnusSeries (R₀ := ZMod p) (f (FreeGroup.powerProduct r k))) =
      (m : ZMod p) * ∑ i : Fin r, ∏ t : Fin (p ^ e), abMat (ZMod p) f (w t) i := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ p ^ e := le_trans hp2 (Nat.le_self_pow (by omega) p)
  obtain ⟨hchoose_lt, hchoose_eq⟩ := zmod_prime_pow_choose (p := p) (m := m) he
  rw [hkm] at hchoose_lt hchoose_eq
  rw [FreeGroup.powerProduct_def, map_list_prod, magnusSeries_list_prod]
  let fs : List (WordSeries (Fin r) (ZMod p)) :=
    (List.finRange r).map fun i ↦ magnusSeries (R₀ := ZMod p) (f (FreeGroup.of i ^ k))
  have hfs_eq : (((List.finRange r).map fun i ↦ (FreeGroup.of i) ^ k).map f).map
      (magnusSeries (R₀ := ZMod p)) = fs := by
    simp [fs, List.map_map, Function.comp_def]
  rw [hfs_eq]
  let L : Fin r → WordSeries (Fin r) (ZMod p) :=
    fun i ↦ ∑ a : Fin r, (abMat (ZMod p) f a i) • WordSeries.X a
  have hL0 : ∀ i : Fin r, coeff (1 : FreeMonoid (Fin r)) (L i) = 0 := fun i ↦ by
    dsimp only [L]; rw [coeff_sum_series]
    exact Finset.sum_eq_zero fun a _ ↦ by
      rw [coeff_smul, ← constantCoeff_apply, constantCoeff_X, smul_zero]
  have hdecomp : ∀ i : Fin r,
      ∃ H : WordSeries (Fin r) (ZMod p),
        (∀ u, wordLen u < 2 → coeff u H = 0) ∧
        magnusSeries (R₀ := ZMod p) (f (FreeGroup.of i)) = 1 + L i + H := by
    intro i
    refine ⟨magnusSeries (R₀ := ZMod p) (f (FreeGroup.of i)) - (1 + L i), fun u hu ↦ ?_, by abel⟩
    rw [coeff_sub_series, coeff_add]
    rcases hu_len : u.toList with _ | ⟨a, _ | ⟨b, bs⟩⟩
    · have hu1 : u = 1 := FreeMonoid.ext hu_len
      subst hu1; rw [coeff_one_magnusSeries, hL0 i]; classical simp
    · have hua : u = FreeMonoid.of a := FreeMonoid.ext hu_len
      subst hua; rw [coeff_of_magnusSeries]
      have hLa : coeff (FreeMonoid.of a) (L i) = abMat (ZMod p) f a i := by
        dsimp only [L]; rw [coeff_sum_series, Finset.sum_eq_single a]
        · classical simp
        · intro b _ hba
          have hne : FreeMonoid.of a ≠ FreeMonoid.of b :=
            fun h ↦ hba (FreeMonoid.of_injective h).symm
          classical simp [hne]
        · intro hmem; exact (hmem (Finset.mem_univ a)).elim
      classical simp [hLa, abMat]
    · dsimp only [wordLen] at hu; rw [hu_len] at hu; simp at hu
  obtain ⟨_, _, hprod_sum⟩ := coeff_prod_eq_sum_of_vanish_between fs (q := p ^ e) hq2
    (by
      intro g hg; rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
      exact coeff_one_magnusSeries _)
    (by
      intro g hg u hu1 huq; rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
      rw [map_pow, magnusSeries_pow]
      obtain ⟨H, hH, hfi⟩ := hdecomp i
      have hZ0 : coeff (1 : FreeMonoid (Fin r)) (L i + H) = 0 := by
        rw [coeff_add, hL0 i, hH 1 (by simp [wordLen]), add_zero]
      rw [hfi, add_assoc]
      exact (coeff_one_add_pow_eq hZ0 hq2 hchoose_lt hchoose_eq).2.1 u hu1 huq)
  have hwlen : wordLen (FreeMonoid.ofList (List.ofFn w)) = p ^ e := by simp [wordLen]
  rw [hprod_sum _ hwlen, List.map_map, sum_finRange_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [map_pow, magnusSeries_pow]
  obtain ⟨H, hH, hfi⟩ := hdecomp i
  have hZ0 : coeff (1 : FreeMonoid (Fin r)) (L i + H) = 0 := by
    rw [coeff_add, hL0 i, hH 1 (by simp [wordLen]), add_zero]
  rw [hfi, add_assoc, (coeff_one_add_pow_eq hZ0 hq2 hchoose_lt hchoose_eq).2.2 _ hwlen,
    coeff_add_pow_eq_pow_of_vanish_lt_two (hL0 i) hH (p ^ e) _ (le_of_eq hwlen),
    coeff_ofList_ofFn_linearCombo_pow]

end ZieschangMagnusProofs

namespace FreeGroup

open TauCeti TauCeti.WordSeries

/-- **Zieschang's Proper-Retract Exclusion for Power Products (1966)**: for every $r \in \mathbb{N}$
and $k \ge 2$, the power product $x_0^k x_1^k \cdots x_{r-1}^k \in F_r$ belongs to no proper
retract of `FreeGroup (Fin r)`. -/
theorem not_mem_isProperRetract_powerProduct {r k : ℕ} (hk : 2 ≤ k)
    {R : Subgroup (FreeGroup (Fin r))} (hR : R.IsProperRetract) :
    powerProduct r k ∉ R := by
  intro hwR
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  have hpFact : Fact p.Prime := ⟨hp⟩
  let e := k.factorization p
  have he1 : 1 ≤ e := hp.factorization_pos_of_dvd (by omega : k ≠ 0) hpk
  have hpe_dvd : p ^ e ∣ k := Nat.ordProj_dvd k p
  let m := k / p ^ e
  have hkm : p ^ e * m = k := Nat.mul_div_cancel' hpe_dvd
  have hpm_not_dvd : ¬ p ∣ m := by
    intro hpm
    have hpe1_dvd : p ^ (e + 1) ∣ k := by
      rw [pow_succ, ← hkm]
      exact mul_dvd_mul_left (p ^ e) hpm
    have hle := (hp.pow_dvd_iff_le_factorization (by omega : k ≠ 0)).mp hpe1_dvd
    omega
  have hm_ne : (m : ZMod p) ≠ 0 := fun h0 ↦ hpm_not_dvd ((ZMod.natCast_eq_zero_iff m p).mp h0)
  obtain ⟨ρ, c, _, hρ_fix, hc0, hcM⟩ := exists_left_kernel_of_isProperRetract (ZMod p) hR
  have hρw : ρ (powerProduct r k) = powerProduct r k := hρ_fix _ hwR
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin r, c a₀ ≠ 0 := Function.ne_iff.mp hc0
  let q := p ^ e
  have hq1 : 1 ≤ q := Nat.one_le_pow e p hp.pos
  let idxPrefix : Fin (q - 1) → Fin q := fun t ↦ ⟨t.val, by omega⟩
  let idxLast : Fin q := ⟨q - 1, by omega⟩
  let Φ : (Fin q → Fin r) → ZMod p := fun w ↦
    (∏ t : Fin (q - 1), c (w (idxPrefix t))) * (if w idxLast = a₀ then 1 else 0)
  have heq_sum :
      ∑ w : Fin q → Fin r, Φ w * coeff (FreeMonoid.ofList (List.ofFn w))
        (magnusSeries (R₀ := ZMod p) (ρ (powerProduct r k))) =
      ∑ w : Fin q → Fin r, Φ w * coeff (FreeMonoid.ofList (List.ofFn w))
        (magnusSeries (R₀ := ZMod p) ((MonoidHom.id (FreeGroup (Fin r))) (powerProduct r k))) := by
    simp [hρw]
  simp_rw [coeff_powerProduct_degree_prime_pow he1 hkm] at heq_sum
  have hfactor : ∀ (M : Matrix (Fin r) (Fin r) (ZMod p)) (i : Fin r),
      ∑ w : Fin q → Fin r, Φ w * ∏ t : Fin q, M (w t) i =
        (∏ _t : Fin (q - 1), ∑ a : Fin r, c a * M a i) * M a₀ i := by
    intro M i
    let splitEquiv : (Fin (q - 1) → Fin r) × Fin r ≃ (Fin q → Fin r) :=
      { toFun := fun p' t ↦ if ht : t.val < q - 1 then p'.1 ⟨t.val, ht⟩ else p'.2
        invFun := fun w ↦ (fun t ↦ w (idxPrefix t), w idxLast)
        left_inv := fun ⟨w', last⟩ ↦ Prod.ext
          (funext fun t ↦ by simp [idxPrefix, t.isLt])
          (by simp [idxLast])
        right_inv := fun w ↦ funext fun t ↦ by
          have ht2 := t.isLt
          by_cases ht : t.val < q - 1
          · simp [idxPrefix, ht]
          · simp only [ht, ↓reduceDIte]; congr 1; ext; simp [idxLast]; omega }
    rw [← Equiv.sum_comp splitEquiv]
    simp only [Fintype.sum_prod_type]
    have hsplit_term : ∀ (w' : Fin (q - 1) → Fin r) (last : Fin r),
        Φ (splitEquiv (w', last)) * ∏ t : Fin q, M (splitEquiv (w', last) t) i =
          (∏ t : Fin (q - 1), (c (w' t) * M (w' t) i)) *
            ((if last = a₀ then 1 else 0) * M last i) := by
      intro w' last
      have hpref : ∀ t : Fin (q - 1), splitEquiv (w', last) (idxPrefix t) = w' t :=
        fun t ↦ by simp [splitEquiv, idxPrefix, t.isLt]
      have hlast : splitEquiv (w', last) idxLast = last := by simp [splitEquiv, idxLast]
      have hprod_q : ∏ t : Fin q, M (splitEquiv (w', last) t) i =
          (∏ t : Fin (q - 1), M (w' t) i) * M last i := by
        have hq_eq : q = (q - 1) + 1 := by omega
        calc ∏ t : Fin q, M (splitEquiv (w', last) t) i
            = ∏ t : Fin ((q - 1) + 1), M (splitEquiv (w', last) (t.cast hq_eq.symm)) i :=
                Fintype.prod_equiv (finCongr hq_eq) _ _ fun _ ↦ rfl
          _ = (∏ t : Fin (q - 1), M (splitEquiv (w', last) (t.castSucc.cast hq_eq.symm)) i) *
                M (splitEquiv (w', last) ((Fin.last (q - 1)).cast hq_eq.symm)) i :=
                Fin.prod_univ_castSucc _
          _ = (∏ t : Fin (q - 1), M (w' t) i) * M last i := by
                congr 1
                · refine Finset.prod_congr rfl fun t _ ↦ ?_
                  have hidx : (t.castSucc.cast hq_eq.symm : Fin q) = idxPrefix t :=
                    Fin.ext rfl
                  rw [hidx, hpref t]
                · have hidx : ((Fin.last (q - 1)).cast hq_eq.symm : Fin q) = idxLast :=
                    Fin.ext (by simp [idxLast])
                  rw [hidx, hlast]
      dsimp only [Φ]
      rw [hprod_q, Finset.prod_mul_distrib]
      have hpref_prod : (∏ t : Fin (q - 1), c (splitEquiv (w', last) (idxPrefix t))) =
          ∏ t : Fin (q - 1), c (w' t) :=
        Finset.prod_congr rfl fun t _ ↦ by rw [hpref]
      rw [hpref_prod, hlast]
      ring
    simp_rw [hsplit_term]
    conv_lhs => arg 2; ext w'; rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, Fintype.prod_sum]
    congr 1
    rw [Finset.sum_eq_single a₀]
    · simp
    · intro b _ hba; simp [hba]
    · intro hmem; exact (hmem (Finset.mem_univ a₀)).elim
  have hswap : ∀ M : Matrix (Fin r) (Fin r) (ZMod p),
      ∑ w : Fin q → Fin r, Φ w * ((m : ZMod p) * ∑ i : Fin r, ∏ t : Fin q, M (w t) i) =
        (m : ZMod p) * ∑ i : Fin r, ∑ w : Fin q → Fin r, Φ w * ∏ t : Fin q, M (w t) i := by
    intro M
    have h1 : ∀ w : Fin q → Fin r,
        Φ w * ((m : ZMod p) * ∑ i : Fin r, ∏ t : Fin q, M (w t) i) =
          (m : ZMod p) * ∑ i : Fin r, Φ w * ∏ t : Fin q, M (w t) i := fun w ↦ by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hswap, hswap] at heq_sum
  have hlhs_zero :
      (m : ZMod p) * ∑ i : Fin r, ∑ w : Fin q → Fin r,
        Φ w * ∏ t : Fin q, abMat (ZMod p) ρ (w t) i = 0 := by
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
    rw [hfactor (abMat (ZMod p) ρ) i]
    have hq2 : 2 ≤ q := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    have hprod0 : ∏ _t : Fin (q - 1), ∑ a : Fin r, c a * abMat (ZMod p) ρ a i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) (hcM i)
    rw [hprod0, zero_mul]
  have hrhs_eq :
      (m : ZMod p) * ∑ i : Fin r, ∑ w : Fin q → Fin r,
        Φ w * ∏ t : Fin q, abMat (ZMod p) (MonoidHom.id _) (w t) i = (m : ZMod p) := by
    have hsum_i : ∑ i : Fin r, ∑ w : Fin q → Fin r,
        Φ w * ∏ t : Fin q, abMat (ZMod p) (MonoidHom.id (FreeGroup (Fin r))) (w t) i = 1 := by
      simp_rw [hfactor, abMat_id (ZMod p) r, Matrix.one_apply]
      rw [Finset.sum_eq_single a₀]
      · simp only [↓reduceIte, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hsum_a : ∑ a : Fin r, c a * (if a = a₀ then (1 : ZMod p) else 0) = c a₀ := by
          rw [Finset.sum_eq_single a₀]
          · simp
          · intro b _ hba; simp [hba]
          · intro hmem; exact (hmem (Finset.mem_univ a₀)).elim
        rw [hsum_a]; exact zmod_pow_prime_pow_sub_one_eq_one ha₀ e he1
      · intro i _ hia; simp [Ne.symm hia]
      · intro hmem; exact (hmem (Finset.mem_univ a₀)).elim
    rw [hsum_i, mul_one]
  rw [hlhs_zero, hrhs_eq] at heq_sum
  exact hm_ne heq_sum.symm

/-- **Zieschang's Proper-Retract Exclusion for Commutator Products (1966)**: for every
$n \in \mathbb{N}$, the genus-$n$ commutator product
$[x_0, x_1][x_2, x_3] \cdots [x_{2n-2}, x_{2n-1}] \in F_{2n}$ belongs to no proper retract of
`FreeGroup (Fin (2 * n))`. -/
theorem not_mem_isProperRetract_commutatorProduct {n : ℕ}
    {R : Subgroup (FreeGroup (Fin (2 * n)))} (hR : R.IsProperRetract) :
    commutatorProduct n ∉ R := by
  intro hwR
  obtain ⟨ρ, c, _, hρ_fix, hc0, hcM⟩ := exists_left_kernel_of_isProperRetract ℚ hR
  have hρw : ρ (commutatorProduct n) = commutatorProduct n := hρ_fix _ hwR
  have hsymp : (abMat ℚ ρ) * sympJ n * (abMat ℚ ρ)ᵀ = sympJ n := by
    ext a b
    have h1 := coeff_commutatorProduct_degree_two n ρ a b
    have h2 := coeff_commutatorProduct_degree_two n (MonoidHom.id (FreeGroup (Fin (2 * n)))) a b
    rw [hρw] at h1
    rw [abMat_id, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at h2
    exact h1.symm.trans h2
  have hdet_ne : (abMat ℚ ρ).det ≠ 0 := by
    intro h0
    have hdet := congrArg Matrix.det hsymp
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at hdet
    exact det_sympJ_ne_zero n hdet.symm
  have hunit : IsUnit (abMat ℚ ρ) := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet_ne)
  obtain ⟨Minv, hMinv⟩ := hunit.exists_right_inv
  apply hc0
  ext i
  calc c i
      = ∑ j : Fin (2 * n), c j * (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℚ) j i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [hji]
          · intro hmem; exact (hmem (Finset.mem_univ i)).elim
    _ = ∑ j : Fin (2 * n), c j * ((abMat ℚ ρ) * Minv) j i := by rw [hMinv]
    _ = ∑ k : Fin (2 * n), (∑ j : Fin (2 * n), c j * abMat ℚ ρ j k) * Minv k i := by
          simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
    _ = 0 := Finset.sum_eq_zero fun k _ ↦ by rw [hcM k, zero_mul]

/-- **Zieschang's Test-Element Theorem for Power Products (1966)**: for every $r \in \mathbb{N}$
and $k \ge 2$, the power product $x_0^k x_1^k \cdots x_{r-1}^k$ is a test element in
`FreeGroup (Fin r)`. -/
theorem isTestElement_powerProduct {r k : ℕ} (hk : 2 ≤ k) :
    Group.IsTestElement (powerProduct r k) :=
  (isTestElement_iff_forall_not_mem_isProperRetract _).mpr fun _ hR ↦
    not_mem_isProperRetract_powerProduct hk hR

/-- **Zieschang's Test-Element Theorem for Commutator Products (1966)**: for every
$n \in \mathbb{N}$, the genus-$n$ commutator product
$[x_0, x_1][x_2, x_3] \cdots [x_{2n-2}, x_{2n-1}]$ is a test element in
`FreeGroup (Fin (2 * n))`. -/
theorem isTestElement_commutatorProduct (n : ℕ) :
    Group.IsTestElement (commutatorProduct n) :=
  (isTestElement_iff_forall_not_mem_isProperRetract _).mpr fun _ hR ↦
    not_mem_isProperRetract_commutatorProduct hR

end FreeGroup

namespace FreeGroupBasis

/-- Basis-relative proper-retract exclusion for Zieschang's $k$-th power product ($k \ge 2$). -/
theorem not_mem_isProperRetract_powerProduct {G : Type*} [Group G] {r k : ℕ}
    (b : FreeGroupBasis (Fin r) G) (hk : 2 ≤ k) {R : Subgroup G} (hR : R.IsProperRetract) :
    b.powerProduct k ∉ R := fun hmem ↦
  FreeGroup.not_mem_isProperRetract_powerProduct hk (hR.map_mulEquiv b.repr)
    ⟨b.powerProduct k, hmem, b.repr.apply_symm_apply _⟩

/-- Basis-relative proper-retract exclusion for Zieschang's commutator product. -/
theorem not_mem_isProperRetract_commutatorProduct {G : Type*} [Group G] {n : ℕ}
    (b : FreeGroupBasis (Fin (2 * n)) G) {R : Subgroup G} (hR : R.IsProperRetract) :
    b.commutatorProduct ∉ R := fun hmem ↦
  FreeGroup.not_mem_isProperRetract_commutatorProduct (hR.map_mulEquiv b.repr)
    ⟨b.commutatorProduct, hmem, b.repr.apply_symm_apply _⟩

/-- Basis-relative test-element theorem for Zieschang's $k$-th power product ($k \ge 2$). -/
theorem isTestElement_powerProduct {G : Type*} [Group G] {r k : ℕ}
    (b : FreeGroupBasis (Fin r) G) (hk : 2 ≤ k) :
    Group.IsTestElement (b.powerProduct k) :=
  b.repr.isTestElement_map_iff.mp
    (by simpa [powerProduct_def] using FreeGroup.isTestElement_powerProduct (r := r) hk)

/-- Basis-relative test-element theorem for Zieschang's commutator product. -/
theorem isTestElement_commutatorProduct {G : Type*} [Group G] {n : ℕ}
    (b : FreeGroupBasis (Fin (2 * n)) G) :
    Group.IsTestElement b.commutatorProduct :=
  b.repr.isTestElement_map_iff.mp
    (by simpa [commutatorProduct_def] using FreeGroup.isTestElement_commutatorProduct n)

end FreeGroupBasis

/-! ### 4. Basis Word-Length Formulas and Length Minimization -/

section LengthMinimization

private def powerWord (r k : ℕ) : List (Fin r × Bool) :=
  (List.finRange r).flatMap fun i ↦ List.replicate k (i, true)

private lemma length_powerWord (r k : ℕ) : (powerWord r k).length = r * k := by
  simp [powerWord, List.length_flatMap, List.map_const', List.sum_replicate]

private lemma mk_powerWord_aux {r : ℕ} (k : ℕ) :
    ∀ l : List (Fin r),
      FreeGroup.mk (l.flatMap fun i ↦ List.replicate k (i, true)) =
        (l.map fun i ↦ (FreeGroup.of i) ^ k).prod
  | [] => by simp [← FreeGroup.one_eq_mk]
  | i :: l => by
    rw [List.flatMap_cons, List.map_cons, List.prod_cons, ← FreeGroup.mul_mk, mk_powerWord_aux k l]
    congr 1
    induction k with
    | zero => simp [← FreeGroup.one_eq_mk]
    | succ k ihk =>
      rw [List.replicate_succ, pow_succ', ← ihk,
        show (i, true) :: List.replicate k (i, true) = [(i, true)] ++ List.replicate k (i, true)
          from rfl, ← FreeGroup.mul_mk, FreeGroup.mk_singleton_eq]
      simp

private lemma mk_powerWord (r k : ℕ) :
    FreeGroup.mk (powerWord r k) = FreeGroup.powerProduct r k := by
  rw [powerWord, FreeGroup.powerProduct_def]; exact mk_powerWord_aux k (List.finRange r)

private lemma isReduced_of_forall_snd_true {α : Type*} :
    ∀ {L : List (α × Bool)}, (∀ p ∈ L, p.2 = true) → FreeGroup.IsReduced L
  | [], _ => FreeGroup.IsReduced.nil
  | [_], _ => FreeGroup.IsReduced.singleton
  | a :: b :: rest, h => by
    rw [FreeGroup.isReduced_cons_cons_iff]
    refine ⟨?_, isReduced_of_forall_snd_true fun p hp ↦ h p (List.mem_cons_of_mem _ hp)⟩
    intro hbar
    have ha := h a List.mem_cons_self
    have hb := h b (List.mem_cons_of_mem _ List.mem_cons_self)
    have h2 := congrArg Prod.snd hbar
    simp [ha, hb] at h2

private lemma isReduced_powerWord (r k : ℕ) : FreeGroup.IsReduced (powerWord r k) := by
  refine isReduced_of_forall_snd_true fun p hp ↦ ?_
  rcases List.mem_flatMap.mp hp with ⟨i, _, hp'⟩
  rw [(List.mem_replicate.mp hp').2]

private def commBlock (n : ℕ) (j : Fin n) : List (Fin (2 * n) × Bool) :=
  [(⟨2 * j.val, by omega⟩, true), (⟨2 * j.val + 1, by omega⟩, true),
   (⟨2 * j.val, by omega⟩, false), (⟨2 * j.val + 1, by omega⟩, false)]

private def commWord (n : ℕ) : List (Fin (2 * n) × Bool) :=
  (List.finRange n).flatMap (commBlock n)

private lemma length_commWord (n : ℕ) : (commWord n).length = 4 * n := by
  simp [commWord, commBlock, List.length_flatMap, List.map_const', List.sum_replicate, mul_comm]

private lemma mk_commWord_aux (n : ℕ) :
    ∀ l : List (Fin n),
      FreeGroup.mk (l.flatMap (commBlock n)) =
        (l.map fun j ↦ ⁅FreeGroup.of (⟨2 * j.val, by omega⟩ : Fin (2 * n)),
          FreeGroup.of (⟨2 * j.val + 1, by omega⟩ : Fin (2 * n))⁆).prod
  | [] => by simp [← FreeGroup.one_eq_mk]
  | j :: l => by
    rw [List.flatMap_cons, List.map_cons, List.prod_cons, ← FreeGroup.mul_mk, mk_commWord_aux n l]
    congr 1

private lemma mk_commWord (n : ℕ) :
    FreeGroup.mk (commWord n) = FreeGroup.commutatorProduct n := by
  rw [commWord, FreeGroup.commutatorProduct_def]; exact mk_commWord_aux n (List.finRange n)

private lemma isReduced_commBlock (n : ℕ) (j : Fin n) : FreeGroup.IsReduced (commBlock n j) := by
  have aux (a b : Fin (2 * n) × Bool) (hab : a.1.val ≠ b.1.val) (h : a =
      FreeGroup.SignedGen.bar b) :
      False := hab (by simpa using congrArg (fun p ↦ p.1.val) h)
  dsimp only [commBlock]
  rw [FreeGroup.isReduced_cons_cons_iff, FreeGroup.isReduced_cons_cons_iff,
    FreeGroup.isReduced_cons_cons_iff]
  exact ⟨aux _ _ (by simp), aux _ _ (by simp), ⟨aux _ _ (by simp), FreeGroup.IsReduced.singleton⟩⟩

private lemma isReduced_commWord_aux (n : ℕ) :
    ∀ (l : List (Fin n)), l.IsChain (fun a b ↦ a.val < b.val) →
      FreeGroup.IsReduced (l.flatMap (commBlock n))
  | [], _ => FreeGroup.IsReduced.nil
  | j :: l, hl => by
    rw [List.flatMap_cons]
    refine FreeGroup.isReduced_append_of_boundary (isReduced_commBlock n j)
      (isReduced_commWord_aux n l hl.tail) fun a b ha hb ↦ ?_
    have ha_eq : a = (⟨2 * j.val + 1, by omega⟩, false) := by
      dsimp only [commBlock] at ha; simp at ha; exact ha.symm
    subst ha_eq
    rcases l with _ | ⟨j', l'⟩
    · simp at hb
    · rw [List.flatMap_cons] at hb; dsimp only [commBlock] at hb
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hb
      subst hb
      have hlt : j.val < j'.val := (List.isChain_cons_cons.mp hl).1
      intro hbar; have h1 := congrArg (fun p ↦ p.1.val) hbar; simp at h1; omega

private lemma isReduced_commWord (n : ℕ) : FreeGroup.IsReduced (commWord n) :=
  isReduced_commWord_aux n (List.finRange n) (List.isChain_iff_getElem.mpr fun _ _ ↦ by simp)

private def countGen {ι : Type*} [DecidableEq ι] (j : ι) (L : List (ι × Bool)) : ℕ :=
  L.countP (fun p ↦ decide (p.1 = j))

private lemma sum_fin_countGen {ι : Type*} [DecidableEq ι] {m : ℕ} (eqv : ι ≃ Fin m)
    (L : List (ι × Bool)) :
    ∑ j : Fin m, countGen (eqv.symm j) L = L.length := by
  induction L with
  | nil => simp [countGen]
  | cons p L ih =>
    simp only [countGen, List.countP_cons, List.length_cons] at ih ⊢
    rw [Finset.sum_add_distrib, ih]
    congr 1
    rw [Finset.sum_eq_single (eqv p.1)]
    · simp
    · intro j _ hjp
      have hne : p.1 ≠ eqv.symm j :=
        fun h ↦ hjp (eqv.symm.injective (h.symm.trans (eqv.symm_apply_apply _).symm))
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ (eqv p.1))).elim

private lemma countGen_eq_pos_add_neg {ι : Type*} [DecidableEq ι] (j : ι) (L : List (ι × Bool)) :
    countGen j L = L.countP (fun p ↦ decide (p = (j, true))) +
      L.countP (fun p ↦ decide (p = (j, false))) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [countGen, List.countP_cons] at ih ⊢
    rw [ih]
    rcases p with ⟨i, _ | _⟩ <;> by_cases hij : i = j <;> simp [hij] <;> omega

private lemma expSum_mk_eq_pos_sub_neg {ι : Type*} [DecidableEq ι] (j : ι) (L : List (ι × Bool)) :
    (FreeGroup.expSum (FreeGroup.mk L)).toAdd j =
      (L.countP (fun p ↦ decide (p = (j, true))) : ℤ) -
        (L.countP (fun p ↦ decide (p = (j, false))) : ℤ) := by
  induction L with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons p L ih =>
    rw [show FreeGroup.mk (p :: L) = FreeGroup.mk [p] * FreeGroup.mk L by
        rw [FreeGroup.mul_mk, List.singleton_append], _root_.map_mul, toAdd_mul,
      Pi.add_apply, ih, List.countP_cons, List.countP_cons]
    rcases p with ⟨i, _ | _⟩ <;> by_cases hij : i = j <;>
      simp [FreeGroup.mk_singleton_eq, hij] <;> omega

private lemma two_le_countGen_of_even_expSum {ι : Type*} [DecidableEq ι] {j : ι}
    {L : List (ι × Bool)} (hex : ∃ s : Bool, (j, s) ∈ L)
    (heven : Even ((FreeGroup.expSum (FreeGroup.mk L)).toAdd j)) :
    2 ≤ countGen j L := by
  rcases hex with ⟨s, hs⟩
  have h1 : 1 ≤ countGen j L := by
    rw [countGen]; exact List.countP_pos_iff.mpr ⟨(j, s), hs, by simp⟩
  rw [countGen_eq_pos_add_neg] at h1 ⊢
  rw [expSum_mk_eq_pos_sub_neg] at heven
  rcases heven with ⟨k, hk⟩; omega

end LengthMinimization

namespace FreeGroupBasis

/-- Relative to the defining rank-$r$ basis `b`, the reduced word length of `b.powerProduct k` is
`r * k`. -/
theorem wordLength_powerProduct {G : Type*} [Group G] {r : ℕ}
    (b : FreeGroupBasis (Fin r) G) (k : ℕ) :
    b.wordLength (b.powerProduct k) = r * k := by
  rw [b.wordLength_eq_norm, b.powerProduct_def, MulEquiv.apply_symm_apply, FreeGroup.norm,
    ← mk_powerWord, FreeGroup.toWord_mk, (isReduced_powerWord r k).reduce_eq, length_powerWord]

/-- **Basis Length Minimization for Zieschang Square Products (1966)**: the defining rank-$r$ basis
`b` minimizes the reduced word length of `b.powerProduct 2` among all free bases of $G$. -/
theorem minimizesLength_powerProduct_two {G : Type u} [Group G] {r : ℕ}
    (b : FreeGroupBasis (Fin r) G) :
    b.MinimizesLength (b.powerProduct 2) := by
  classical
  rw [b.minimizesLength_iff]
  intro κ b'
  let eqv : κ ≃ Fin r := Equiv.ofFreeGroupEquiv (b'.repr.symm.trans b.repr)
  rw [b.wordLength_powerProduct 2, b'.wordLength_eq_norm, FreeGroup.norm, ← sum_fin_countGen eqv]
  calc r * 2
      = ∑ _j : Fin r, 2 := by simp
    _ ≤ ∑ j : Fin r, countGen (eqv.symm j) (b'.repr (b.powerProduct 2)).toWord := by
        refine Finset.sum_le_sum fun j _ ↦ two_le_countGen_of_even_expSum ?_ ?_
        · by_contra! hnot
          have hsimp :=
            b'.isSimpleElement_of_not_mem_toWord (w := b.powerProduct 2) (i₀ := eqv.symm j) hnot
          obtain ⟨H, hH, hmem⟩ := Group.isSimpleElement_iff.mp hsimp
          exact b.not_mem_isProperRetract_powerProduct (by omega) hH.isProperRetract hmem
        · rw [FreeGroup.mk_toWord]
          exact b'.even_expSum_of_mem_squareCommutator
            (eqv.symm j) b.powerProduct_two_mem_squareCommutator

/-- Relative to the defining rank-$2n$ basis `b`, the reduced word length of `b.commutatorProduct`
is `4 * n`. -/
theorem wordLength_commutatorProduct {G : Type*} [Group G] {n : ℕ}
    (b : FreeGroupBasis (Fin (2 * n)) G) :
    b.wordLength b.commutatorProduct = 4 * n := by
  rw [b.wordLength_eq_norm, b.commutatorProduct_def, MulEquiv.apply_symm_apply, FreeGroup.norm,
    ← mk_commWord, FreeGroup.toWord_mk, (isReduced_commWord n).reduce_eq, length_commWord]

/-- **Basis Length Minimization for Zieschang Commutator Products (1966)**: the defining
rank-$2n$ basis `b` minimizes the reduced word length of `b.commutatorProduct` among all free
bases of $G$. -/
theorem minimizesLength_commutatorProduct {G : Type u} [Group G] {n : ℕ}
    (b : FreeGroupBasis (Fin (2 * n)) G) :
    b.MinimizesLength b.commutatorProduct := by
  classical
  rw [b.minimizesLength_iff]
  intro κ b'
  let eqv : κ ≃ Fin (2 * n) := Equiv.ofFreeGroupEquiv (b'.repr.symm.trans b.repr)
  rw [b.wordLength_commutatorProduct, b'.wordLength_eq_norm, FreeGroup.norm,
    ← sum_fin_countGen eqv]
  calc 4 * n
      = ∑ _j : Fin (2 * n), 2 := by simp; ring
    _ ≤ ∑ j : Fin (2 * n), countGen (eqv.symm j) (b'.repr b.commutatorProduct).toWord := by
        refine Finset.sum_le_sum fun j _ ↦ two_le_countGen_of_even_expSum ?_ ?_
        · by_contra! hnot
          have hsimp :=
            b'.isSimpleElement_of_not_mem_toWord (w := b.commutatorProduct) (i₀ := eqv.symm j) hnot
          obtain ⟨H, hH, hmem⟩ := Group.isSimpleElement_iff.mp hsimp
          exact b.not_mem_isProperRetract_commutatorProduct hH.isProperRetract hmem
        · rw [FreeGroup.mk_toWord]
          have hmap : (commutator G).map b'.repr.toMonoidHom ≤ commutator (FreeGroup κ) := by
            rw [commutator_def, Subgroup.map_commutator]
            exact Subgroup.commutator_mono le_top le_top
          have hzero : (FreeGroup.expSum (b'.repr b.commutatorProduct)).toAdd (eqv.symm j) = 0 :=
            FreeGroup.expSum_eq_zero_of_mem_commutator (eqv.symm j)
              (hmap ⟨b.commutatorProduct, b.commutatorProduct_mem_commutator, rfl⟩)
          rw [hzero]; exact Even.zero

end FreeGroupBasis
end
