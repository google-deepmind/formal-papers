module

public import PaperLib.AlgebraicTopology.SegalGammaSet.EilenbergMacLane
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Subset-Sum $\mathbb{S}$-Modules, Tolerance Spaces, and $\mathbb{S}$-Dimension

Develops subset-sum sub-$\mathbb{S}$-modules $(HA)_X \subseteq HA$, the unit-ball
$\mathbb{S}$-algebra $\|HR\|_1$ and its action on $(H\mathbb{R})_{[-r, r]}$, the categories of
tolerance spaces $\mathcal{T}$, pointed tolerance spaces $\mathcal{T}_*$, and tolerant
$\mathbb{S}$-modules $\Gamma\mathcal{T}_*$, metric tolerant $\mathbb{S}$-modules, and the
$\mathbb{S}$-dimension $\dim_{\mathbb{S}}(E)$ with isomorphism and pullback invariance.

All results are proved under standard Lean axioms.

## References

* Alain Connes, Caterina Consani, *Riemann-Roch for the ring $\mathbb Z$*, arXiv:2306.00456
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SegalGammaSet

open CategoryTheory

universe u

/-! ### Section 1: Subset-Sum Sub-$\mathbb{S}$-Modules $(HA)_X$ -/

section SubsetSum

/-- Predicate asserting that every subset sum $\sum_{j \in Z} a_j$ of $a : \mathrm{Fin}\,k \to A$
belongs to $X \subseteq A$. -/
def IsSubsetSumIn {A : Type u} [AddCommMonoid A] (X : Set A) {k : ℕ} (a : Fin k → A) : Prop :=
  ∀ Z : Finset (Fin k), ∑ j ∈ Z, a j ∈ X

lemma isSubsetSumIn_def {A : Type u} [AddCommMonoid A] (X : Set A) {k : ℕ} (a : Fin k → A) :
    IsSubsetSumIn X a ↔ ∀ Z : Finset (Fin k), ∑ j ∈ Z, a j ∈ X := Iff.rfl

@[simp, grind =] lemma isSubsetSumIn_iff {A : Type u} [AddCommMonoid A] (X : Set A) {k : ℕ}
    (a : Fin k → A) : IsSubsetSumIn X a ↔ ∀ Z : Finset (Fin k), ∑ j ∈ Z, a j ∈ X := Iff.rfl

lemma forall_mem_of_isSubsetSumIn {A : Type u} [AddCommMonoid A] {X : Set A} {k : ℕ}
    {a : Fin k → A} (ha : IsSubsetSumIn X a) (i : Fin k) : a i ∈ X := by simpa using ha {i}

lemma isSubsetSumIn_zero {A : Type u} [AddCommMonoid A] {X : Set A} (hX : (0 : A) ∈ X) (k : ℕ) :
    IsSubsetSumIn X (0 : Fin k → A) := fun _ ↦ by simpa using hX

lemma isSubsetSumIn_mono {A : Type u} [AddCommMonoid A] {X Y : Set A} (hXY : X ⊆ Y) {k : ℕ}
    {a : Fin k → A} (ha : IsSubsetSumIn X a) : IsSubsetSumIn Y a := fun Z ↦ hXY (ha Z)

/-- Fiber-sum pushforward along $f : k_+ \to \ell_+$ in $\Gamma^{\mathrm{op}}$ preserves
`IsSubsetSumIn X`. -/
theorem isSubsetSumIn_emMapFun {A : Type u} [AddCommMonoid A] {X : Set A} {k ℓ : ℕ}
    (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) {a : Fin k → A} (ha : IsSubsetSumIn X a) :
    IsSubsetSumIn X (emMapFun f a) := by
  classical
  intro Z'
  let Z : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ ∃ r ∈ Z', f i.succ = r.succ
  have hsum : (∑ r ∈ Z', emMapFun f a r) = ∑ i ∈ Z, a i := by
    simp only [emMapFun_def]; rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ Z
    · simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      obtain ⟨r₀, hr₀, hfi⟩ := hi
      exact (Finset.sum_eq_single r₀ (fun r _ hr ↦ by simp [hfi, Fin.succ_inj.ne.mpr hr.symm])
        (fun h ↦ absurd hr₀ h)).trans (by simp [hfi])
    · simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and] at hi
      rw [ite_eq_right_iff.mpr fun ⟨r, hr, hfr⟩ ↦ absurd hfr (hi r hr)]
      exact Finset.sum_eq_zero fun r hr ↦ by simp [hi r hr]
  rw [hsum]; exact ha Z

/-- Subset-sum sub-$\mathbb{S}$-module $(HA)_X \subseteq HA$ for $0 \in X \subseteq A$. -/
def subsetSumSubSModule (A : Type u) [AddCommMonoid A] (X : Set A) (hX : (0 : A) ∈ X) :
    SubSModule (emSModule A) where
  carrier k := {a : Fin k → A | IsSubsetSumIn X a}
  zero_mem' k := isSubsetSumIn_zero hX k
  map_mem' {_ _} f {_} ha := isSubsetSumIn_emMapFun f ha

lemma subsetSumSubSModule_def (A : Type u) [AddCommMonoid A] (X : Set A) (hX : (0 : A) ∈ X)
    (k : ℕ) : (subsetSumSubSModule A X hX).carrier k = {a : Fin k → A | IsSubsetSumIn X a} := rfl

@[simp, grind =] lemma mem_subsetSumSubSModule_iff {A : Type u} [AddCommMonoid A] {X : Set A}
    (hX : (0 : A) ∈ X) {k : ℕ} {a : Fin k → A} :
    a ∈ (subsetSumSubSModule A X hX).carrier k ↔ IsSubsetSumIn X a := Iff.rfl

lemma subsetSumSubSModule_mono {A : Type u} [AddCommMonoid A] {X Y : Set A}
    (hX : (0 : A) ∈ X) (hY : (0 : A) ∈ Y) (hXY : X ⊆ Y) :
    subsetSumSubSModule A X hX ≤ subsetSumSubSModule A Y hY :=
  fun _ _ ha ↦ isSubsetSumIn_mono hXY ha

/-- The underlying $\mathbb{S}$-module $(HA)_X$ of `subsetSumSubSModule A X hX`. -/
def subsetSumSModule (A : Type u) [AddCommMonoid A] (X : Set A) (hX : (0 : A) ∈ X) : SModule.{u} :=
  (subsetSumSubSModule A X hX).toSModule

lemma subsetSumSModule_def (A : Type u) [AddCommMonoid A] (X : Set A) (hX : (0 : A) ∈ X) :
    subsetSumSModule A X hX = (subsetSumSubSModule A X hX).toSModule := rfl

@[grind =] lemma subsetSumSModule_obj (A : Type u) [AddCommMonoid A] (X : Set A)
    (hX : (0 : A) ∈ X) (k : ℕ) :
    (subsetSumSModule A X hX).obj k = (subsetSumSubSModule A X hX).carrier k := rfl

@[simp, grind =] lemma subsetSumSModule_zero_val (A : Type u) [AddCommMonoid A] (X : Set A)
    (hX : (0 : A) ∈ X) (k : ℕ) : ((subsetSumSModule A X hX).zero k).val = (0 : Fin k → A) := rfl

@[simp, grind =] lemma subsetSumSModule_map_val (A : Type u) [AddCommMonoid A] (X : Set A)
    (hX : (0 : A) ∈ X) {k ℓ : ℕ} (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ)
    (a : (subsetSumSModule A X hX).obj k) :
    ((subsetSumSModule A X hX).map f a).val = emMapFun f a.val := rfl

/-- Canonical level-$1$ identification $(HA)_X(1_+) \simeq X$. -/
def subsetSumObjOneEquiv {A : Type u} [AddCommMonoid A] {X : Set A} (hX : (0 : A) ∈ X) :
    (subsetSumSModule A X hX).obj 1 ≃ X where
  toFun a := ⟨a.val 0, forall_mem_of_isSubsetSumIn a.property 0⟩
  invFun x := ⟨fun _ ↦ x.val, fun Z ↦ by
    rcases Finset.subset_singleton_iff.mp (Finset.subset_univ Z) with rfl | rfl
    · simpa using hX
    · simp [x.property]⟩
  left_inv a := Subtype.ext (funext fun i ↦ congrArg a.val (Subsingleton.elim 0 i))
  right_inv _ := Subtype.ext rfl

@[simp, grind =] lemma subsetSumObjOneEquiv_apply {A : Type u} [AddCommMonoid A] {X : Set A}
    (hX : (0 : A) ∈ X) (a : (subsetSumSModule A X hX).obj 1) :
    ((subsetSumObjOneEquiv hX a : X) : A) = a.val 0 := rfl

@[simp, grind =] lemma subsetSumObjOneEquiv_symm_apply {A : Type u} [AddCommMonoid A] {X : Set A}
    (hX : (0 : A) ∈ X) (x : X) (i : Fin 1) :
    (((subsetSumObjOneEquiv hX).symm x).val : Fin 1 → A) i = x.val := rfl

/-- When $X \subseteq A$ is symmetric in an additive commutative group $A$, $(HA)_X$ is a
sub-$\mathbb{S}[\pm 1]$-module of $HA$. -/
def subsetSumSubSpmModule (A : Type u) [AddCommGroup A] (X : Set A) (hX0 : (0 : A) ∈ X)
    (hXneg : ∀ x ∈ X, -x ∈ X) : SubSpmModule (emSpmModule A) where
  toSubSModule := subsetSumSubSModule A X hX0
  neg_mem' {k} {a} ha Z := by
    let v : Fin k → A := a
    have hsum : (∑ j ∈ Z, (-v) j) = -∑ j ∈ Z, v j := by simp [Finset.sum_neg_distrib]
    change (∑ j ∈ Z, (-v) j) ∈ X; rw [hsum]; exact hXneg _ (ha Z)

/-- Partial-sum criterion in $(HA)_X$: a tuple $x_1, \dots, x_k$ sums to $y$ iff
$y_0 = \sum_i (x_i)_0$ and every subset sum lies in $X$. -/
theorem subsetSumSModule_isPartialSum_iff {A : Type u} [AddCommMonoid A] {X : Set A}
    (hX : (0 : A) ∈ X) {k : ℕ} (xs : Fin k → (subsetSumSModule A X hX).obj 1)
    (y : (subsetSumSModule A X hX).obj 1) :
    (subsetSumSModule A X hX).IsPartialSum xs y ↔
      y.val 0 = ∑ i : Fin k, (xs i).val 0 ∧ IsSubsetSumIn X (fun i : Fin k ↦ (xs i).val 0) := by
  let S := subsetSumSubSModule A X hX
  rw [SModule.isPartialSum_iff]
  refine ⟨fun ⟨z, hz, hy⟩ ↦ ?_, fun ⟨hy0, hsub⟩ ↦ ?_⟩
  · let z' : S.carrier k := z; let zf : Fin k → A := z'.val
    have hz_eq : zf = fun i : Fin k ↦ (xs i).val 0 := funext fun i ↦ by
      have hi : emMapFun (SegalGammaOp.coordProj k i) zf = (xs i).val := congrArg Subtype.val (hz i)
      rw [emMapFun_coordProj] at hi; exact congrFun hi 0
    have hy' : emMapFun (SegalGammaOp.foldMap k) zf = y.val := congrArg Subtype.val hy
    rw [emMapFun_foldMap, hz_eq] at hy'
    exact ⟨(congrFun hy' 0).symm, hz_eq ▸ z'.property⟩
  · let z : S.carrier k := ⟨fun i ↦ (xs i).val 0, hsub⟩
    refine ⟨z, fun i ↦ Subtype.ext ?_, Subtype.ext (funext fun r ↦ ?_)⟩
    · change emMapFun (SegalGammaOp.coordProj k i) (fun i ↦ (xs i).val 0) = (xs i).val
      rw [emMapFun_coordProj]; funext r; rw [Subsingleton.elim r 0]
    · rw [Subsingleton.elim r 0]
      change emMapFun (SegalGammaOp.foldMap k) (fun i ↦ (xs i).val 0) 0 = y.val 0
      rw [emMapFun_foldMap, hy0]

end SubsetSum

/-! ### Section 2: Normed $\mathbb{S}$-Algebras and $\mathbb{S}$-Algebra Modules -/

section RealSymmetricInterval

private lemma zero_mem_Icc_neg_self {r : ℝ} (hr : 0 ≤ r) : (0 : ℝ) ∈ Set.Icc (-r) r :=
  Set.mem_Icc.mpr ⟨neg_nonpos.mpr hr, hr⟩

private lemma sum_pos_eq_sum_max_zero {k : ℕ} (a : Fin k → ℝ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ 0 < a j), a j) = ∑ j : Fin k, max (a j) 0 := by
  classical
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ ↦ by
    by_cases hj : 0 < a j
    · simp [hj, max_eq_left hj.le]
    · simp [hj, max_eq_right (le_of_not_gt hj)]

private lemma sum_neg_eq_sum_max_neg_zero {k : ℕ} (a : Fin k → ℝ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ a j < 0), (-a j)) =
      ∑ j : Fin k, max (-a j) 0 := by
  classical simpa only [neg_pos] using sum_pos_eq_sum_max_zero (fun j ↦ -a j)

/-- For $r \ge 0$, $a \in (H\mathbb{R})_{[-r, r]}(k_+)$ iff both its positive-part sum and its
negative-part sum are at most $r$. -/
theorem mem_subsetSumSubSModule_real_Icc_iff {r : ℝ} (hr : 0 ≤ r) {k : ℕ} (a : Fin k → ℝ) :
    a ∈ (subsetSumSubSModule ℝ (Set.Icc (-r) r)
      (Set.mem_Icc.mpr ⟨neg_nonpos.mpr hr, hr⟩)).carrier k ↔
      (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ 0 < a j), a j) ≤ r ∧
        (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ a j < 0), (-a j)) ≤ r := by
  classical
  refine ⟨fun ha ↦ ⟨(ha _).2, ?_⟩, fun ⟨hpos, hneg⟩ Z ↦ ?_⟩
  · have hlow : -r ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ a j < 0), a j := (ha _).1
    rw [Finset.sum_neg_distrib]; linarith
  · rw [sum_pos_eq_sum_max_zero] at hpos; rw [sum_neg_eq_sum_max_neg_zero] at hneg
    have hbd : ∀ b : Fin k → ℝ, (∑ j : Fin k, max (b j) 0) ≤ r → (∑ j ∈ Z, b j) ≤ r := fun b hb ↦
      calc (∑ j ∈ Z, b j) ≤ ∑ j ∈ Z, max (b j) 0 := Finset.sum_le_sum fun j _ ↦ le_max_left _ 0
        _ ≤ ∑ j : Fin k, max (b j) 0 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Z)
            fun _ _ _ ↦ le_max_right _ 0
        _ ≤ r := hb
    have hns := hbd (fun j ↦ -a j) hneg
    rw [Finset.sum_neg_distrib] at hns
    exact ⟨by linarith, hbd a hpos⟩

/-- The unit-ball $\mathbb{S}$-algebra $\|HR\|_1 \subseteq HR$ for a `SeminormedRing R` with
`NormOneClass R`. -/
def normOneSAlgebra (R : Type u) [SeminormedRing R] [NormOneClass R] : SAlgebra.{u} where
  toSModule := (normSubSpmModule R 1 zero_le_one).toSubSModule.toSModule
  one := ⟨fun _ ↦ 1, (mem_normSubSpmModule_iff zero_le_one).mpr (by simp)⟩
  mul {k ℓ} x y := ⟨(emSAlgebra R).mul x.val y.val, (mem_normSubSpmModule_iff zero_le_one).mpr <| by
    have hmul := IsNormBounded.emSAlgebra_mul
      ((mem_normSubSpmModule_iff zero_le_one).mp x.property)
        ((mem_normSubSpmModule_iff zero_le_one).mp y.property)
    rwa [mul_one] at hmul⟩
  mul_zero_left _ := Subtype.ext ((emSAlgebra R).mul_zero_left _)
  mul_zero_right _ := Subtype.ext ((emSAlgebra R).mul_zero_right _)
  mul_naturality f g x y := Subtype.ext ((emSAlgebra R).mul_naturality f g x.val y.val)
  one_mul y := Subtype.ext ((emSAlgebra R).one_mul y.val)
  mul_one x := Subtype.ext ((emSAlgebra R).mul_one x.val)
  mul_assoc x y z := Subtype.ext ((emSAlgebra R).mul_assoc x.val y.val z.val)

lemma normOneSAlgebra_def (R : Type u) [SeminormedRing R] [NormOneClass R] (k : ℕ) :
    (normOneSAlgebra R).obj k = (normSubSpmModule R 1 zero_le_one).carrier k := rfl

@[simp, grind =] lemma normOneSAlgebra_mul_val (R : Type u) [SeminormedRing R] [NormOneClass R]
    {k ℓ : ℕ} (x : (normOneSAlgebra R).obj k) (y : (normOneSAlgebra R).obj ℓ) :
    (((normOneSAlgebra R).mul x y : (normSubSpmModule R 1 zero_le_one).carrier (k * ℓ)).val) =
      (emSAlgebra R).mul (x : (normSubSpmModule R 1 zero_le_one).carrier k).val
        (y : (normSubSpmModule R 1 zero_le_one).carrier ℓ).val := rfl

/-- The normed $\mathbb{S}$-algebra $\|H\mathbb{R}\|_1$. -/
noncomputable def normRealOneSAlgebra : SAlgebra.{0} := normOneSAlgebra ℝ

lemma normRealOneSAlgebra_def : normRealOneSAlgebra = normOneSAlgebra ℝ := rfl

/-- Left module structure over an $\mathbb{S}$-algebra $A$ on an $\mathbb{S}$-module $M$. -/
structure SAlgebraModule (A : SAlgebra.{u}) (M : SModule.{u}) : Type (u + 1) where
  /-- Smash action $A(k_+) \times M(\ell_+) \to M((k \cdot \ell)_+)$. -/
  act : ∀ {k ℓ : ℕ}, A.obj k → M.obj ℓ → M.obj (k * ℓ)
  /-- Left basepoint absorption. -/
  act_zero_left : ∀ {k ℓ : ℕ} (y : M.obj ℓ), act (A.zero k) y = M.zero (k * ℓ)
  /-- Right basepoint absorption. -/
  act_zero_right : ∀ {k ℓ : ℕ} (x : A.obj k), act x (M.zero ℓ) = M.zero (k * ℓ)
  /-- Bifunctorial naturality along `SegalGammaOp.smashMap`. -/
  act_naturality : ∀ {k₁ ℓ₁ k₂ ℓ₂ : ℕ} (f : SegalGammaOp.mk k₁ ⟶ SegalGammaOp.mk ℓ₁)
    (g : SegalGammaOp.mk k₂ ⟶ SegalGammaOp.mk ℓ₂) (x : A.obj k₁) (y : M.obj k₂),
    M.map (SegalGammaOp.smashMap f g) (act x y) = act (A.map f x) (M.map g y)
  /-- Left unitality along `SegalGammaOp.smashLeftUnitor`. -/
  one_act : ∀ {ℓ : ℕ} (y : M.obj ℓ),
    M.map (SegalGammaOp.smashLeftUnitor (SegalGammaOp.mk ℓ)).hom (act A.one y) = y
  /-- Associativity along `SegalGammaOp.smashAssociator`. -/
  mul_act : ∀ {k ℓ m : ℕ} (x : A.obj k) (y : A.obj ℓ) (z : M.obj m),
    M.map (SegalGammaOp.smashAssociator
      (SegalGammaOp.mk k) (SegalGammaOp.mk ℓ) (SegalGammaOp.mk m)).hom
      (act (A.mul x y) z) = act x (act y z)

private lemma mul_real_max_sum_le {r : ℝ} (hr : 0 ≤ r) {k ℓ : ℕ}
    {α : Fin k → ℝ} (hα : ∑ i : Fin k, ‖α i‖ ≤ 1) {a : Fin ℓ → ℝ}
    (ha_pos : (∑ j : Fin ℓ, max (a j) 0) ≤ r) (ha_neg : (∑ j : Fin ℓ, max (-a j) 0) ≤ r) :
    (∑ p : Fin (k * ℓ), max ((emSAlgebra ℝ).mul α a p) 0) ≤ r := by
  have hpt : ∀ c x : ℝ, max (c * x) 0 ≤ |c| * max (if 0 ≤ c then x else -x) 0 := fun c x ↦ by
    split_ifs with hc
    · rw [abs_of_nonneg hc]; rcases le_total 0 x with hx | hx
      · rw [max_eq_left (mul_nonneg hc hx), max_eq_left hx]
      · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc hx), max_eq_right hx, mul_zero]
    · push Not at hc; rw [abs_of_neg hc]; rcases le_total 0 x with hx | hx
      · rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg hc.le hx),
          max_eq_right (neg_nonpos.mpr hx), mul_zero]
      · rw [max_eq_left (mul_nonneg_of_nonpos_of_nonpos hc.le hx),
          max_eq_left (neg_nonneg.mpr hx), show -c * -x = c * x by ring]
  rw [← finProdFinEquiv.sum_comp]; simp only [Fintype.sum_prod_type, emSAlgebra_mul_finProdFinEquiv]
  calc (∑ i : Fin k, ∑ j : Fin ℓ, max (α i * a j) 0)
      ≤ ∑ i : Fin k, ∑ j : Fin ℓ, |α i| * max (if 0 ≤ α i then a j else -a j) 0 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt (α i) (a j)
    _ = ∑ i : Fin k, |α i| * ∑ j : Fin ℓ, max (if 0 ≤ α i then a j else -a j) 0 :=
        Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ i : Fin k, |α i| * r := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (by split_ifs <;> assumption) (abs_nonneg _)
    _ = (∑ i : Fin k, ‖α i‖) * r := by rw [Finset.sum_mul]; simp only [Real.norm_eq_abs]
    _ ≤ 1 * r := mul_le_mul_of_nonneg_right hα hr
    _ = r := one_mul r

/-- Smash multiplication in $H\mathbb{R}$ by an $\ell^1$-unit-ball tuple preserves
$(H\mathbb{R})_{[-r, r]}$. -/
theorem mul_real_Icc_mem {r : ℝ} (hr : 0 ≤ r) {k ℓ : ℕ}
    {α : Fin k → ℝ} (hα : ∑ i : Fin k, ‖α i‖ ≤ 1) {a : Fin ℓ → ℝ}
    (ha : a ∈ (subsetSumSubSModule ℝ (Set.Icc (-r) r)
      (Set.mem_Icc.mpr ⟨neg_nonpos.mpr hr, hr⟩)).carrier ℓ) :
    (fun p : Fin (k * ℓ) ↦ (emSAlgebra ℝ).mul α a p) ∈
      (subsetSumSubSModule ℝ (Set.Icc (-r) r)
        (Set.mem_Icc.mpr ⟨neg_nonpos.mpr hr, hr⟩)).carrier (k * ℓ) := by
  let m : Fin (k * ℓ) → ℝ := (emSAlgebra ℝ).mul α a
  change m ∈ (subsetSumSubSModule ℝ (Set.Icc (-r) r) (zero_mem_Icc_neg_self hr)).carrier (k * ℓ)
  rw [mem_subsetSumSubSModule_real_Icc_iff hr] at ha ⊢
  obtain ⟨ha_pos, ha_neg⟩ := ha
  rw [sum_pos_eq_sum_max_zero] at ha_pos ⊢; rw [sum_neg_eq_sum_max_neg_zero] at ha_neg ⊢
  refine ⟨mul_real_max_sum_le hr hα ha_pos ha_neg, ?_⟩
  have hneg : ∀ p : Fin (k * ℓ), -(m p) = (emSAlgebra ℝ).mul (-α) a p := fun p ↦ by
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
    simp only [m, emSAlgebra_mul_finProdFinEquiv, Pi.neg_apply, neg_mul]
  simp_rw [hneg]; exact mul_real_max_sum_le hr (by simpa using hα) ha_pos ha_neg

/-- Left action of $\|H\mathbb{R}\|_1$ on $(H\mathbb{R})_{[-r, r]}$ for $r \ge 0$. -/
noncomputable def normRealOneActRealIcc (r : ℝ) (hr : 0 ≤ r) :
    SAlgebraModule normRealOneSAlgebra
      (subsetSumSModule ℝ (Set.Icc (-r) r) (Set.mem_Icc.mpr ⟨neg_nonpos.mpr hr, hr⟩)) where
  act α a := ⟨(emSAlgebra ℝ).mul α.val a.val,
    mul_real_Icc_mem hr ((mem_normSubSpmModule_iff zero_le_one).mp α.property) a.property⟩
  act_zero_left _ := Subtype.ext ((emSAlgebra ℝ).mul_zero_left _)
  act_zero_right _ := Subtype.ext ((emSAlgebra ℝ).mul_zero_right _)
  act_naturality f g α a := Subtype.ext ((emSAlgebra ℝ).mul_naturality f g α.val a.val)
  one_act a := Subtype.ext ((emSAlgebra ℝ).one_mul a.val)
  mul_act α β a := Subtype.ext ((emSAlgebra ℝ).mul_assoc α.val β.val a.val)

@[simp, grind =] lemma normRealOneActRealIcc_act_val (r : ℝ) (hr : 0 ≤ r) {k ℓ : ℕ}
    (α : normRealOneSAlgebra.obj k)
    (a : (subsetSumSModule ℝ (Set.Icc (-r) r)
      (Set.mem_Icc.mpr ⟨neg_nonpos.mpr hr, hr⟩)).obj ℓ) :
    ((normRealOneActRealIcc r hr).act α a).val =
      (emSAlgebra ℝ).mul (α : (normSubSpmModule ℝ 1 zero_le_one).carrier k).val a.val := rfl

end RealSymmetricInterval

/-! ### Section 3: Tolerance Spaces, Tolerant $\mathbb{S}$-Modules, and $\dim_{\mathbb{S}}$ -/

section TolerantSModules

/-- A tolerance space $(X, \mathcal{R})$: a carrier equipped with a reflexive symmetric relation. -/
@[ext] structure ToleranceSpace : Type (u + 1) where
  /-- Underlying carrier type $X$. -/
  carrier : Type u
  /-- Tolerance relation $\mathcal{R} \subseteq X \times X$. -/
  rel : Set (carrier × carrier)
  /-- Reflexivity of $\mathcal{R}$. -/
  refl' : ∀ x : carrier, (x, x) ∈ rel
  /-- Symmetry of $\mathcal{R}$. -/
  symm' : ∀ {x y : carrier}, (x, y) ∈ rel → (y, x) ∈ rel

/-- Morphisms of tolerance spaces: maps preserving the tolerance relation. -/
@[ext] structure ToleranceSpace.Hom (X Y : ToleranceSpace.{u}) : Type u where
  /-- Underlying function $X \to Y$. -/
  toFun : X.carrier → Y.carrier
  /-- Preservation of the tolerance relation. -/
  map_rel' : ∀ {x y : X.carrier}, (x, y) ∈ X.rel → (toFun x, toFun y) ∈ Y.rel

/-- Category structure on tolerance spaces. -/
instance ToleranceSpace.instLargeCategory : LargeCategory ToleranceSpace.{u} where
  Hom := ToleranceSpace.Hom; id _ := ⟨_root_.id, fun h ↦ h⟩
  comp f g := ⟨g.toFun ∘ f.toFun, fun h ↦ g.map_rel' (f.map_rel' h)⟩

/-- A pointed tolerance space $(X, x_0, \mathcal{R})$. -/
@[ext] structure PointedToleranceSpace : Type (u + 1) extends ToleranceSpace.{u} where
  /-- Distinguished basepoint $* \in X$. -/
  base : carrier

/-- Morphisms of pointed tolerance spaces: tolerance- and basepoint-preserving maps. -/
@[ext] structure PointedToleranceSpace.Hom (X Y : PointedToleranceSpace.{u}) : Type u where
  /-- Underlying function $X \to Y$. -/
  toFun : X.carrier → Y.carrier
  /-- Preservation of the tolerance relation. -/
  map_rel' : ∀ {x y : X.carrier}, (x, y) ∈ X.rel → (toFun x, toFun y) ∈ Y.rel
  /-- Preservation of the distinguished basepoint. -/
  map_base' : toFun X.base = Y.base

/-- Category structure on pointed tolerance spaces. -/
instance PointedToleranceSpace.instLargeCategory : LargeCategory PointedToleranceSpace.{u} where
  Hom := PointedToleranceSpace.Hom; id _ := ⟨_root_.id, fun h ↦ h, rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, fun h ↦ g.map_rel' (f.map_rel' h),
    by simp [f.map_base', g.map_base']⟩

/-- A tolerant $\mathbb{S}$-module (object of $\Gamma\mathcal{T}_*$): an $\mathbb{S}$-module
equipped with a functorial family of levelwise tolerance relations. -/
structure GammaTolerance : Type (u + 1) extends SModule.{u} where
  /-- Levelwise tolerance relation $\mathcal{R}_k \subseteq E(k_+) \times E(k_+)$. -/
  rel : ∀ k : ℕ, Set (obj k × obj k)
  /-- Reflexivity at every level. -/
  rel_refl' : ∀ (k : ℕ) (x : obj k), (x, x) ∈ rel k
  /-- Symmetry at every level. -/
  rel_symm' : ∀ (k : ℕ) {x y : obj k}, (x, y) ∈ rel k → (y, x) ∈ rel k
  /-- Functoriality of tolerance relations along morphisms in $\Gamma^{\mathrm{op}}$. -/
  map_rel' : ∀ {k ℓ : ℕ} (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) {x y : obj k},
    (x, y) ∈ rel k → (map f x, map f y) ∈ rel ℓ

namespace GammaTolerance

/-- Levelwise tolerance relation predicate `E.Rel k x y` expressing `(x, y) ∈ E.rel k`. -/
def Rel (E : GammaTolerance.{u}) (k : ℕ) (x y : E.obj k) : Prop := (x, y) ∈ E.rel k

lemma rel_def (E : GammaTolerance.{u}) (k : ℕ) (x y : E.obj k) :
    E.Rel k x y ↔ (x, y) ∈ E.rel k := Iff.rfl

@[simp, grind =] lemma rel_iff (E : GammaTolerance.{u}) (k : ℕ) (x y : E.obj k) :
    E.Rel k x y ↔ (x, y) ∈ E.rel k := Iff.rfl

lemma rel_refl (E : GammaTolerance.{u}) (k : ℕ) (x : E.obj k) : E.Rel k x x := E.rel_refl' k x

lemma rel_symm (E : GammaTolerance.{u}) (k : ℕ) {x y : E.obj k} (h : E.Rel k x y) :
    E.Rel k y x := E.rel_symm' k h

lemma map_rel (E : GammaTolerance.{u}) {k ℓ : ℕ} (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ)
    {x y : E.obj k} (h : E.Rel k x y) : E.Rel ℓ (E.map f x) (E.map f y) := E.map_rel' f h

/-- The pointed tolerance space $E(k_+) \in \mathcal{T}_*$ at level $k$. -/
def levelSpace (E : GammaTolerance.{u}) (k : ℕ) : PointedToleranceSpace.{u} where
  carrier := E.obj k; rel := E.rel k; refl' := E.rel_refl' k
  symm' := E.rel_symm' k; base := E.zero k

/-- Morphisms $\varphi : E \longrightarrow F$ in $\Gamma\mathcal{T}_*$. -/
@[ext] structure Hom (E F : GammaTolerance.{u}) : Type u where
  /-- Underlying morphism of $\mathbb{S}$-modules. -/
  toHom : E.toSModule ⟶ F.toSModule
  /-- Preservation of the levelwise tolerance relations. -/
  map_rel' : ∀ (k : ℕ) {x y : E.obj k},
    (x, y) ∈ E.rel k → (toHom.app k x, toHom.app k y) ∈ F.rel k

/-- Category structure on tolerant $\mathbb{S}$-modules. -/
instance instLargeCategory : LargeCategory GammaTolerance.{u} where
  Hom := Hom; id E := ⟨𝟙 E.toSModule, fun _ {_ _} h ↦ h⟩
  comp φ ψ := ⟨φ.toHom ≫ ψ.toHom, fun k {_ _} h ↦ ψ.map_rel' k (φ.map_rel' k h)⟩

@[ext] lemma hom_ext {E F : GammaTolerance.{u}} {φ ψ : E ⟶ F}
    (h : ∀ (k : ℕ) (x : E.obj k), φ.toHom.app k x = ψ.toHom.app k x) : φ = ψ :=
  Hom.ext (SModule.hom_ext h)

@[simp, grind =] lemma id_toHom (E : GammaTolerance.{u}) :
    (𝟙 E : E ⟶ E).toHom = 𝟙 E.toSModule := rfl

@[simp, grind =] lemma comp_toHom {E F G : GammaTolerance.{u}} (φ : E ⟶ F) (ψ : F ⟶ G) :
    (φ ≫ ψ).toHom = φ.toHom ≫ ψ.toHom := rfl

lemma hom_map_rel {E F : GammaTolerance.{u}} (φ : E ⟶ F) (k : ℕ) {x y : E.obj k}
    (h : E.Rel k x y) : F.Rel k (φ.toHom.app k x) (φ.toHom.app k y) := φ.map_rel' k h

end GammaTolerance

/-- Diagonal tolerance functor equipping an $\mathbb{S}$-module with levelwise equality. -/
def diagGammaTolerance : SModule.{u} ⥤ GammaTolerance.{u} where
  obj M :=
    { toSModule := M, rel := fun k ↦ {p : M.obj k × M.obj k | p.1 = p.2}
      rel_refl' := fun _ _ ↦ rfl, rel_symm' := fun _ {_ _} h ↦ h.symm
      map_rel' := fun {_ _} f {_ _} h ↦ congrArg (M.map f) h }
  map φ := ⟨φ, fun k {_ _} h ↦ congrArg (φ.app k) h⟩

@[simp, grind =] lemma diagGammaTolerance_obj_toSModule (M : SModule.{u}) :
    (diagGammaTolerance.obj M).toSModule = M := rfl

@[simp, grind =] lemma diagGammaTolerance_rel_iff (M : SModule.{u}) (k : ℕ) (x y : M.obj k) :
    (diagGammaTolerance.obj M).Rel k x y ↔ x = y := Iff.rfl

/-- Metric tolerant $\mathbb{S}$-module $(HA, d)_r$ for a seminormed abelian group $A$ and
threshold $r \ge 0$, with $(x, y) \in \mathcal{R}_k \iff x - y \in (HA)_{\overline{B}(0, r)}(k_+)$.
-/
def metricTolerantModule {A : Type u} [SeminormedAddCommGroup A]
    (r : ℝ) (hr : 0 ≤ r) : GammaTolerance.{u} where
  toSModule := emSModule A
  rel k := {p : (Fin k → A) × (Fin k → A) | IsSubsetSumIn (Metric.closedBall (0 : A) r) (p.1 - p.2)}
  rel_refl' k (x : Fin k → A) := by
    change IsSubsetSumIn (Metric.closedBall (0 : A) r) (x - x)
    rw [sub_self]; exact isSubsetSumIn_zero (Metric.mem_closedBall_self hr) k
  rel_symm' k {x y : Fin k → A} h Z := by
    have hZ := h Z
    simp only [Pi.sub_apply, Metric.mem_closedBall, dist_zero_right] at hZ ⊢
    have hneg : (∑ j ∈ Z, (y j - x j)) = -(∑ j ∈ Z, (x j - y j)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ (neg_sub (x j) (y j)).symm
    rw [hneg, norm_neg]; exact hZ
  map_rel' {k ℓ} f {x y : Fin k → A} h := by
    have hsub : emMapFun f x - emMapFun f y = emMapFun f (x - y) := by
      ext j; simp only [Pi.sub_apply, emMapFun_def]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    change IsSubsetSumIn (Metric.closedBall (0 : A) r) (emMapFun f x - emMapFun f y)
    rw [hsub]; exact isSubsetSumIn_emMapFun f h

@[simp] lemma metricTolerantModule_toSModule (A : Type u)
    [SeminormedAddCommGroup A] (r : ℝ) (hr : 0 ≤ r) :
    (metricTolerantModule (A := A) r hr).toSModule = emSModule A := rfl

lemma metricTolerantModule_rel_one_iff (A : Type u)
    [SeminormedAddCommGroup A] (r : ℝ) (hr : 0 ≤ r)
    (x y : (metricTolerantModule (A := A) r hr).obj 1) :
    (metricTolerantModule (A := A) r hr).Rel 1 x y ↔ dist (x 0) (y 0) ≤ r := by
  change IsSubsetSumIn (Metric.closedBall (0 : A) r) (fun i : Fin 1 ↦ x i - y i) ↔
    dist (x 0) (y 0) ≤ r
  rw [isSubsetSumIn_iff]
  refine ⟨fun h ↦ by simpa [dist_eq_norm] using h {0}, fun h Z ↦ ?_⟩
  rcases Finset.subset_singleton_iff.mp (Finset.subset_univ Z) with rfl | rfl
  · simp [hr]
  · simpa [dist_eq_norm] using h

/-- Indexed $\mathbb{S}$-generating family $v : \mathrm{Fin}\,k \to E(1_+)$: pairwise unrelated
terms whose $\{0, 1\}$-partial sums cover $E(1_+)$ up to $\mathcal{R}_1$. -/
def IsSGeneratingFamily (E : GammaTolerance.{u}) {k : ℕ} (v : Fin k → E.obj 1) : Prop :=
  (∀ i j : Fin k, i ≠ j → ¬ E.Rel 1 (v i) (v j)) ∧
    ∀ x : E.obj 1, ∃ (α : Fin k → Bool) (y : E.obj 1),
      E.toSModule.IsPartialSum (fun i ↦ if α i then v i else E.zero 1) y ∧ E.Rel 1 x y

lemma isSGeneratingFamily_def (E : GammaTolerance.{u}) {k : ℕ} (v : Fin k → E.obj 1) :
    IsSGeneratingFamily E v ↔ (∀ i j : Fin k, i ≠ j → ¬ E.Rel 1 (v i) (v j)) ∧
      ∀ x : E.obj 1, ∃ (α : Fin k → Bool) (y : E.obj 1),
        E.toSModule.IsPartialSum (fun i ↦ if α i then v i else E.zero 1) y ∧ E.Rel 1 x y := Iff.rfl

lemma IsSGeneratingFamily.injective {E : GammaTolerance.{u}} {k : ℕ} {v : Fin k → E.obj 1}
    (hv : IsSGeneratingFamily E v) : Function.Injective v := fun i j hij ↦ by
  by_contra hne; exact hv.1 i j hne (hij ▸ E.rel_refl 1 (v i))

/-- Finite $\mathbb{S}$-generating subset $F \subseteq E(1_+)$. -/
def IsSGeneratingSet (E : GammaTolerance.{u}) (F : Finset (E.obj 1)) : Prop :=
  (∀ x ∈ F, ∀ y ∈ F, x ≠ y → ¬ E.Rel 1 x y) ∧
    ∀ x : E.obj 1, ∃ (e : Fin F.card ≃ F) (α : F → Bool) (y : E.obj 1),
      E.toSModule.IsPartialSum (fun i ↦ if α (e i) then (e i).val else E.zero 1) y ∧ E.Rel 1 x y

lemma isSGeneratingSet_def (E : GammaTolerance.{u}) (F : Finset (E.obj 1)) :
    IsSGeneratingSet E F ↔ (∀ x ∈ F, ∀ y ∈ F, x ≠ y → ¬ E.Rel 1 x y) ∧
      ∀ x : E.obj 1, ∃ (e : Fin F.card ≃ F) (α : F → Bool) (y : E.obj 1),
        E.toSModule.IsPartialSum (fun i ↦ if α (e i) then (e i).val else E.zero 1) y ∧
          E.Rel 1 x y := Iff.rfl

private lemma isPartialSum_reindex {M : SModule.{u}} {k ℓ : ℕ} (σ : Fin k ≃ Fin ℓ)
    (x : Fin k → M.obj 1) (s : M.obj 1) :
    M.IsPartialSum x s ↔ M.IsPartialSum (fun j ↦ x (σ.symm j)) s := by
  let eOp : SegalGammaOp.mk k ≅ SegalGammaOp.mk ℓ := SegalGammaOp.isoOfNonzeroEquiv σ
  have hfold : eOp.hom ≫ SegalGammaOp.foldMap ℓ = SegalGammaOp.foldMap k := by
    ext i; cases i using Fin.cases <;> rfl
  have hproj : ∀ j : Fin ℓ,
      eOp.hom ≫ SegalGammaOp.coordProj ℓ j = SegalGammaOp.coordProj k (σ.symm j) := fun j ↦ by
    ext i; cases i using Fin.cases with
    | zero => rfl
    | succ r => dsimp only [eOp]; simp [SegalGammaOp.coordProj_def, Equiv.eq_symm_apply]
  refine ⟨fun ⟨z, hx, hs⟩ ↦ ⟨M.map eOp.hom z, fun j ↦ by rw [← M.map_comp, hproj j, hx],
      by rw [← M.map_comp, hfold, hs]⟩, fun ⟨w, hw, hs⟩ ↦ ⟨M.map eOp.inv w, fun i ↦ ?_, ?_⟩⟩
  · have h1 : M.map (SegalGammaOp.coordProj ℓ (σ i)) w = x i := by simpa using hw (σ i)
    have hp : eOp.hom ≫ SegalGammaOp.coordProj ℓ (σ i) = SegalGammaOp.coordProj k i := by
      simpa using hproj (σ i)
    rw [← M.map_comp, ← hp, Iso.inv_hom_id_assoc, h1]
  · rw [← M.map_comp, ← hfold, Iso.inv_hom_id_assoc, hs]

private lemma isPartialSum_embed {M : SModule.{u}} {k m : ℕ} (ι : Fin k ↪ Fin m)
    (x : Fin k → M.obj 1) (y : M.obj 1) (h : M.IsPartialSum x y) :
    M.IsPartialSum (fun j : Fin m ↦
      if hj : ∃ i : Fin k, ι i = j then x (Classical.choose hj) else M.zero 1) y := by
  classical
  let f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk m :=
    SegalGammaOp.homMk (Fin.cases 0 fun i ↦ (ι i).succ) Fin.cases_zero
  obtain ⟨z, hx, hy⟩ := h
  refine ⟨M.map f z, fun j ↦ ?_, ?_⟩
  · rw [← M.map_comp]; dsimp only
    split_ifs with hj
    · set i₀ := Classical.choose hj; have hi₀ : ι i₀ = j := Classical.choose_spec hj
      have hp : f ≫ SegalGammaOp.coordProj m j = SegalGammaOp.coordProj k i₀ := by
        ext r; cases r using Fin.cases with
        | zero => rfl
        | succ i =>
          by_cases hEq : i = i₀
          · subst hEq; simp [f, hi₀]
          · have hne : ι i ≠ j := fun h' ↦ hEq (ι.injective (h'.trans hi₀.symm))
            simp [f, hEq, hne]
      rw [hp, hx i₀]
    · have hp : f ≫ SegalGammaOp.coordProj m j =
          SegalGammaOp.zeroHom (SegalGammaOp.mk k) (SegalGammaOp.mk 1) := by
        ext r; cases r using Fin.cases with
        | zero => rfl
        | succ i => have hne : ι i ≠ j := fun h' ↦ hj ⟨i, h'⟩; simp [f, hne]
      rw [hp, M.map_zeroHom]
  · have hfold : f ≫ SegalGammaOp.foldMap m = SegalGammaOp.foldMap k := by
      ext r; cases r using Fin.cases <;> rfl
    rw [← M.map_comp, hfold, hy]

/-- Generating finite subsets of size $k$ correspond to generating families of length $k$. -/
theorem exists_isSGeneratingSet_iff (E : GammaTolerance.{u}) (k : ℕ) :
    (∃ F : Finset (E.obj 1), F.card = k ∧ IsSGeneratingSet E F) ↔
      ∃ v : Fin k → E.obj 1, IsSGeneratingFamily E v := by
  classical
  refine ⟨fun ⟨F, hcard, hsep, hcov⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · let e : F ≃ Fin k := Fintype.equivFinOfCardEq ((Fintype.card_coe F).trans hcard)
    refine ⟨fun i ↦ (e.symm i).val, fun i j hij ↦ hsep _ (e.symm i).property _ (e.symm j).property
      (fun hval ↦ hij (e.symm.injective (Subtype.ext hval))), fun x ↦ ?_⟩
    obtain ⟨e', α, y, hsum, hrel⟩ := hcov x
    have hre := (isPartialSum_reindex (e'.trans e)
      (fun i ↦ if α (e' i) then (e' i).val else E.zero 1) y).mp hsum
    have hfun : (fun j : Fin k ↦
        if α (e' ((e'.trans e).symm j)) then (e' ((e'.trans e).symm j)).val else E.zero 1) =
        (fun j : Fin k ↦ if α (e.symm j) then (e.symm j).val else E.zero 1) :=
      funext fun j ↦ by simp
    exact ⟨fun i ↦ α (e.symm i), y, hfun ▸ hre, hrel⟩
  · let F : Finset (E.obj 1) := Finset.univ.map ⟨v, hv.injective⟩
    have hcard : F.card = k := by simp [F]
    refine ⟨F, hcard, fun x hx y hy hne ↦ ?_, fun x ↦ ?_⟩
    · simp only [F, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and] at hx hy
      obtain ⟨i, rfl⟩ := hx; obtain ⟨j, rfl⟩ := hy
      exact hv.1 i j fun hij ↦ hne (congrArg v hij)
    · obtain ⟨α, y, hsum, hrel⟩ := hv.2 x
      let e0 : Fin k ≃ F := Equiv.ofBijective
        (fun i ↦ ⟨v i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
        ⟨fun _ _ h ↦ hv.injective (congrArg Subtype.val h), fun ⟨_, hb⟩ ↦ by
          simp only [F, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
            true_and] at hb
          obtain ⟨i, rfl⟩ := hb; exact ⟨i, rfl⟩⟩
      let e : Fin F.card ≃ F := (finCongr hcard).trans e0
      have hre := (isPartialSum_reindex (finCongr hcard).symm
        (fun i ↦ if α i then v i else E.zero 1) y).mp hsum
      have hfun : (fun j : Fin F.card ↦
          if α ((finCongr hcard).symm.symm j) then v ((finCongr hcard).symm.symm j)
          else E.zero 1) =
          (fun j : Fin F.card ↦ if α (e0.symm (e j)) then (e j).val else E.zero 1) :=
        funext fun j ↦ by simp [e]; rfl
      exact ⟨e, fun b ↦ α (e0.symm b), y, hfun ▸ hre, hrel⟩

/-- Arbitrary $\mathbb{S}$-generating subset $F \subseteq E(1_+)$: pairwise unrelated elements
whose finite subsets' $\{0, 1\}$-partial sums cover $E(1_+)$ up to $\mathcal{R}_1$. -/
def IsSGeneratingSubset (E : GammaTolerance.{u}) (F : Set (E.obj 1)) : Prop :=
  (∀ x ∈ F, ∀ y ∈ F, x ≠ y → ¬ E.Rel 1 x y) ∧
    ∀ x : E.obj 1, ∃ (S : Finset (E.obj 1)) (_ : (S : Set (E.obj 1)) ⊆ F)
      (e : Fin S.card ≃ S) (α : S → Bool) (y : E.obj 1),
      E.toSModule.IsPartialSum (fun i ↦ if α (e i) then (e i).val else E.zero 1) y ∧ E.Rel 1 x y

lemma isSGeneratingSubset_def (E : GammaTolerance.{u}) (F : Set (E.obj 1)) :
    IsSGeneratingSubset E F ↔ (∀ x ∈ F, ∀ y ∈ F, x ≠ y → ¬ E.Rel 1 x y) ∧
      ∀ x : E.obj 1, ∃ (S : Finset (E.obj 1)) (_ : (S : Set (E.obj 1)) ⊆ F)
        (e : Fin S.card ≃ S) (α : S → Bool) (y : E.obj 1),
        E.toSModule.IsPartialSum (fun i ↦ if α (e i) then (e i).val else E.zero 1) y ∧
          E.Rel 1 x y := Iff.rfl

/-- For finite $F \subseteq E(1_+)$, `IsSGeneratingSubset E F` agrees with
`IsSGeneratingSet E hF.toFinset`. -/
theorem isSGeneratingSubset_finite_iff (E : GammaTolerance.{u}) {F : Set (E.obj 1)}
    (hF : F.Finite) : IsSGeneratingSubset E F ↔ IsSGeneratingSet E hF.toFinset := by
  classical
  refine ⟨fun ⟨hsep, hcov⟩ ↦
      ⟨fun x hx y hy ↦ hsep x (hF.mem_toFinset.mp hx) y (hF.mem_toFinset.mp hy), fun x ↦ ?_⟩,
    fun ⟨hsep, hcov⟩ ↦
      ⟨fun x hx y hy ↦ hsep x (hF.mem_toFinset.mpr hx) y (hF.mem_toFinset.mpr hy), fun x ↦ ?_⟩⟩
  · obtain ⟨S, hSF, eS, αS, y, hsum, hrel⟩ := hcov x
    let eF : Fin hF.toFinset.card ≃ hF.toFinset :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe hF.toFinset)).symm
    let ι : Fin S.card ↪ Fin hF.toFinset.card :=
      ⟨fun i ↦ eF.symm ⟨(eS i).val, hF.mem_toFinset.mpr (hSF (eS i).property)⟩, fun i j hij ↦
        eS.injective (Subtype.ext (congrArg (fun u : hF.toFinset ↦ u.val) (eF.symm.injective hij)))⟩
    let αF : hF.toFinset → Bool := fun a ↦ if ha : a.val ∈ S then αS ⟨a.val, ha⟩ else false
    have hpad := isPartialSum_embed ι (fun i ↦ if αS (eS i) then (eS i).val else E.zero 1) y hsum
    have hfun : (fun j : Fin hF.toFinset.card ↦
        if hj : ∃ i : Fin S.card, ι i = j then
          if αS (eS (Classical.choose hj)) then (eS (Classical.choose hj)).val else E.zero 1
        else E.zero 1) =
        (fun j : Fin hF.toFinset.card ↦ if αF (eF j) then (eF j).val else E.zero 1) := by
      funext j
      by_cases hj : ∃ i : Fin S.card, ι i = j
      · have hval : (eF j).val = (eS (Classical.choose hj)).val := by
          have hi : ι (Classical.choose hj) = j := Classical.choose_spec hj
          conv_lhs => rw [← hi]
          exact congrArg Subtype.val (eF.apply_symm_apply ⟨(eS (Classical.choose hj)).val,
            hF.mem_toFinset.mpr (hSF (eS (Classical.choose hj)).property)⟩)
        have hmem : (eF j).val ∈ S := hval ▸ (eS (Classical.choose hj)).property
        have hα : αF (eF j) = αS (eS (Classical.choose hj)) := by
          have hsub : (⟨(eF j).val, hmem⟩ : S) = eS (Classical.choose hj) := Subtype.ext hval
          dsimp only [αF]
          split_ifs
          rw [hsub]
        simp [hj, hα, hval]
      · have hnot : (eF j).val ∉ S := fun hmem ↦ by
          refine hj ⟨eS.symm ⟨(eF j).val, hmem⟩, eF.injective (Subtype.ext ?_)⟩
          have h1 : (eF (ι (eS.symm ⟨(eF j).val, hmem⟩))).val =
              (eS (eS.symm ⟨(eF j).val, hmem⟩)).val :=
            congrArg Subtype.val (eF.apply_symm_apply _)
          exact h1.trans (congrArg Subtype.val (eS.apply_symm_apply ⟨(eF j).val, hmem⟩))
        simp [hj, αF, hnot]
    exact ⟨eF, αF, y, hfun ▸ hpad, hrel⟩
  · obtain ⟨e, α, y, hsum, hrel⟩ := hcov x
    exact ⟨hF.toFinset, hF.coe_toFinset.subset, e, α, y, hsum, hrel⟩

/-- Predicate asserting that $E$ admits an $\mathbb{S}$-generating family of cardinality $k$. -/
def HasSGeneratingDim (E : GammaTolerance.{u}) (k : ℕ) : Prop :=
  ∃ v : Fin k → E.obj 1, IsSGeneratingFamily E v

lemma hasSGeneratingDim_def (E : GammaTolerance.{u}) (k : ℕ) :
    HasSGeneratingDim E k ↔ ∃ v : Fin k → E.obj 1, IsSGeneratingFamily E v := Iff.rfl

lemma hasSGeneratingDim_iff_finset (E : GammaTolerance.{u}) (k : ℕ) :
    HasSGeneratingDim E k ↔ ∃ F : Finset (E.obj 1), F.card = k ∧ IsSGeneratingSet E F :=
  (exists_isSGeneratingSet_iff E k).symm

/-- The $\mathbb{S}$-dimension $\dim_{\mathbb{S}}(E) \in \mathbb{N} \cup \{\infty\}$ of a tolerant
$\mathbb{S}$-module. -/
noncomputable def sDim (E : GammaTolerance.{u}) : ENat :=
  sInf {n : ENat | ∃ k : ℕ, n = k ∧ HasSGeneratingDim E k}

lemma sDim_def (E : GammaTolerance.{u}) :
    sDim E = sInf {n : ENat | ∃ k : ℕ, n = k ∧ HasSGeneratingDim E k} := rfl

theorem le_sDim_iff (E : GammaTolerance.{u}) (m : ENat) :
    m ≤ sDim E ↔ ∀ k : ℕ, HasSGeneratingDim E k → m ≤ k := by
  rw [sDim_def, le_sInf_iff]
  exact ⟨fun h k hk ↦ h k ⟨k, rfl, hk⟩, fun h _ ⟨k, hk1, hk2⟩ ↦ hk1 ▸ h k hk2⟩

theorem sDim_le_coe_iff (E : GammaTolerance.{u}) (m : ℕ) :
    sDim E ≤ m ↔ ∃ k ≤ m, HasSGeneratingDim E k := by
  refine ⟨fun hle ↦ ?_, fun ⟨k, hkm, hk⟩ ↦
    (sInf_le ⟨k, rfl, hk⟩ : sDim E ≤ k).trans (by exact_mod_cast hkm)⟩
  by_contra h
  have hgt : ∀ k : ℕ, HasSGeneratingDim E k → ((m + 1 : ℕ) : ENat) ≤ k := fun k hk ↦ by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge fun hkm ↦ h ⟨k, hkm, hk⟩)
  have hnat : m + 1 ≤ m := by exact_mod_cast ((le_sDim_iff E _).mpr hgt).trans hle
  omega

theorem sDim_eq_coe_iff (E : GammaTolerance.{u}) (m : ℕ) :
    sDim E = m ↔ HasSGeneratingDim E m ∧ ∀ k < m, ¬ HasSGeneratingDim E k := by
  refine ⟨fun h ↦ ?_, fun ⟨hm, hmin⟩ ↦ le_antisymm ((sDim_le_coe_iff E m).mpr ⟨m, le_rfl, hm⟩)
    ((le_sDim_iff E m).mpr fun k hk ↦ by exact_mod_cast Nat.le_of_not_lt fun hlt ↦ hmin k hlt hk)⟩
  obtain ⟨k, hkm, hk⟩ := (sDim_le_coe_iff E m).mp h.le
  have hmk : m ≤ k := by exact_mod_cast (le_sDim_iff E m).mp h.ge k hk
  refine ⟨(Nat.le_antisymm hkm hmk) ▸ hk, fun j hj hgen ↦ ?_⟩
  have hmj : m ≤ j := by exact_mod_cast (le_sDim_iff E m).mp h.ge j hgen
  omega

lemma sDim_le_of_isSGeneratingFamily {E : GammaTolerance.{u}} {k : ℕ}
    {v : Fin k → E.obj 1} (hv : IsSGeneratingFamily E v) : sDim E ≤ k :=
  (sDim_le_coe_iff E k).mpr ⟨k, le_rfl, v, hv⟩

theorem sDim_zero_iff (E : GammaTolerance.{u}) :
    sDim E = 0 ↔ ∀ x : E.obj 1, E.Rel 1 x (E.zero 1) := by
  rw [show (0 : ENat) = ((0 : ℕ) : ENat) from rfl, sDim_eq_coe_iff]
  refine ⟨fun ⟨⟨_, _, hcov⟩, _⟩ x ↦ ?_, fun h ↦ ⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun x ↦
    ⟨Fin.elim0, E.zero 1, (E.toSModule.isPartialSum_zero_iff _ _).mpr rfl, h x⟩⟩,
    fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩⟩
  obtain ⟨_, y, hsum, hrel⟩ := hcov x
  rw [SModule.isPartialSum_zero_iff] at hsum; exact hsum ▸ hrel

lemma diag_isSGeneratingFamily_iff (M : SModule.{u}) {k : ℕ} (v : Fin k → M.obj 1) :
    IsSGeneratingFamily (diagGammaTolerance.obj M) v ↔
      Function.Injective v ∧ ∀ x : M.obj 1, ∃ α : Fin k → Bool,
        M.IsPartialSum (fun i ↦ if α i then v i else M.zero 1) x := by
  refine ⟨fun hv ↦ ⟨hv.injective, fun x ↦ ?_⟩, fun ⟨hinj, hcov⟩ ↦
    ⟨fun i j hij hrel ↦ hij (hinj hrel), fun x ↦ ?_⟩⟩
  · obtain ⟨α, y, hsum, hrel⟩ := hv.2 x; have hxy : x = y := hrel; exact ⟨α, hxy ▸ hsum⟩
  · obtain ⟨α, hsum⟩ := hcov x; exact ⟨α, x, hsum, rfl⟩

theorem sDim_diag_zero_iff (M : SModule.{u}) :
    sDim (diagGammaTolerance.obj M) = 0 ↔ Subsingleton (M.obj 1) := by
  rw [sDim_zero_iff]
  exact ⟨fun h ↦ ⟨fun x y ↦ (h x).trans (h y).symm⟩, fun h x ↦ @Subsingleton.elim _ h x (M.zero 1)⟩

/-- $\dim_{\mathbb{S}}(E)$ equals the infimum of `Set.encard` over all $\mathbb{S}$-generating
subsets $F \subseteq E(1_+)$. -/
theorem sDim_eq_sInf_set_encard (E : GammaTolerance.{u}) :
    sDim E = sInf {n : ENat | ∃ F : Set (E.obj 1), n = F.encard ∧ IsSGeneratingSubset E F} := by
  refine le_antisymm ?_ ?_
  · rw [le_sInf_iff]; rintro n ⟨F, rfl, hFgen⟩
    by_cases hFin : F.Finite
    · have hdim : HasSGeneratingDim E hFin.toFinset.card := (hasSGeneratingDim_iff_finset E _).mpr
        ⟨hFin.toFinset, rfl, (isSGeneratingSubset_finite_iff E hFin).mp hFgen⟩
      rw [hFin.encard_eq_coe_toFinset_card]; exact sInf_le ⟨hFin.toFinset.card, rfl, hdim⟩
    · rw [Set.Infinite.encard_eq hFin]; exact le_top
  · rw [sDim_def, le_sInf_iff]; rintro n ⟨k, rfl, hk⟩
    obtain ⟨F, rfl, hFset⟩ := (hasSGeneratingDim_iff_finset E k).mp hk
    have hsub : IsSGeneratingSubset E (F : Set (E.obj 1)) :=
      (isSGeneratingSubset_finite_iff E F.finite_toSet).mpr (by simpa using hFset)
    exact sInf_le ⟨(F : Set (E.obj 1)), (Set.encard_coe_eq_coe_finsetCard F).symm, hsub⟩

private lemma hasSGeneratingDim_of_iso {E₁ E₂ : GammaTolerance.{u}} (e : E₁ ≅ E₂) (k : ℕ)
    (h : HasSGeneratingDim E₁ k) : HasSGeneratingDim E₂ k := by
  obtain ⟨v, hsep, hcov⟩ := h
  refine ⟨fun i ↦ e.hom.toHom.app 1 (v i), fun i j hij hrel ↦ hsep i j hij ?_, fun x ↦ ?_⟩
  · have hcomp : ∀ z : E₁.obj 1, e.inv.toHom.app 1 (e.hom.toHom.app 1 z) = z :=
      fun z ↦ congrArg (fun η : E₁ ⟶ E₁ ↦ η.toHom.app 1 z) e.hom_inv_id
    simpa [hcomp] using e.inv.map_rel' 1 hrel
  · obtain ⟨α, y, hsum, hrel⟩ := hcov (e.inv.toHom.app 1 x)
    have hfun : (fun i ↦ e.hom.toHom.app 1 (if α i then v i else E₁.zero 1)) =
        (fun i ↦ if α i then e.hom.toHom.app 1 (v i) else E₂.zero 1) :=
      funext fun i ↦ by split_ifs <;> simp
    have hx : e.hom.toHom.app 1 (e.inv.toHom.app 1 x) = x :=
      congrArg (fun η : E₂ ⟶ E₂ ↦ η.toHom.app 1 x) e.inv_hom_id
    exact ⟨α, e.hom.toHom.app 1 y, hfun ▸ hsum.map e.hom.toHom, hx ▸ e.hom.map_rel' 1 hrel⟩

/-- Invariance of $\dim_{\mathbb{S}}(E)$ under isomorphisms in `GammaTolerance`. -/
theorem sDim_eq_of_iso {E₁ E₂ : GammaTolerance.{u}} (e : E₁ ≅ E₂) : sDim E₁ = sDim E₂ := by
  have hiff : ∀ k : ℕ, HasSGeneratingDim E₁ k ↔ HasSGeneratingDim E₂ k :=
    fun k ↦ ⟨hasSGeneratingDim_of_iso e k, hasSGeneratingDim_of_iso e.symm k⟩
  simp only [sDim_def, hiff]

/-- Pullback $\varphi^* E$ of a tolerant $\mathbb{S}$-module $E$ along $\varphi : M \to E$. -/
def pullbackGammaTolerance {M : SModule.{u}} (E : GammaTolerance.{u})
    (φ : M ⟶ E.toSModule) : GammaTolerance.{u} where
  toSModule := M
  rel k := {p : M.obj k × M.obj k | (φ.app k p.1, φ.app k p.2) ∈ E.rel k}
  rel_refl' k x := E.rel_refl' k (φ.app k x)
  rel_symm' k {_ _} h := E.rel_symm' k h
  map_rel' {k ℓ} f {x y} h := by
    change (φ.app ℓ (M.map f x), φ.app ℓ (M.map f y)) ∈ E.rel ℓ
    rw [SModule.naturality, SModule.naturality]; exact E.map_rel' f h

lemma pullbackGammaTolerance_def {M : SModule.{u}} (E : GammaTolerance.{u}) (φ : M ⟶ E.toSModule) :
    (pullbackGammaTolerance E φ).toSModule = M ∧ ∀ k : ℕ, (pullbackGammaTolerance E φ).rel k =
      {p : M.obj k × M.obj k | (φ.app k p.1, φ.app k p.2) ∈ E.rel k} := ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =] lemma pullbackGammaTolerance_toSModule {M : SModule.{u}}
    (E : GammaTolerance.{u}) (φ : M ⟶ E.toSModule) :
    (pullbackGammaTolerance E φ).toSModule = M := rfl

@[simp, grind =] lemma pullbackGammaTolerance_rel_iff {M : SModule.{u}}
    (E : GammaTolerance.{u}) (φ : M ⟶ E.toSModule) (k : ℕ) (x y : M.obj k) :
    (pullbackGammaTolerance E φ).Rel k x y ↔ E.Rel k (φ.app k x) (φ.app k y) := Iff.rfl

theorem hasSGeneratingDim_of_pullback {M : SModule.{u}} {E : GammaTolerance.{u}}
    (φ : M ⟶ E.toSModule) (hsurj : Function.Surjective (φ.app 1)) {k : ℕ}
    (hgen : HasSGeneratingDim (pullbackGammaTolerance E φ) k) : HasSGeneratingDim E k := by
  obtain ⟨v, hsep, hcov⟩ := hgen; let v' : Fin k → M.obj 1 := v
  refine ⟨fun i ↦ φ.app 1 (v' i), fun i j hij hrel ↦ hsep i j hij hrel, fun b ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hsurj b; obtain ⟨α, y, hsum, hrel⟩ := hcov a; let y' : M.obj 1 := y
  have hfun : (fun i ↦ φ.app 1 (if α i then v' i else M.zero 1)) =
      (fun i ↦ if α i then φ.app 1 (v' i) else E.zero 1) := funext fun i ↦ by split_ifs <;> simp
  exact ⟨α, φ.app 1 y', hfun ▸ hsum.map φ, hrel⟩

theorem hasSGeneratingDim_pullback_iff {M : SModule.{u}} {E : GammaTolerance.{u}}
    (φ : M ⟶ E.toSModule) (hsurj : Function.Surjective (φ.app 1))
    (hex : ∀ {k : ℕ} (xs : Fin k → M.obj 1), ∃ y : M.obj 1, M.IsPartialSum xs y)
    (huniq : ∀ {k : ℕ} (xs : Fin k → E.obj 1) (y₁ y₂ : E.obj 1),
      E.toSModule.IsPartialSum xs y₁ → E.toSModule.IsPartialSum xs y₂ → y₁ = y₂) (k : ℕ) :
    HasSGeneratingDim (pullbackGammaTolerance E φ) k ↔ HasSGeneratingDim E k := by
  refine ⟨hasSGeneratingDim_of_pullback φ hsurj, fun ⟨w, hsep, hcov⟩ ↦ ?_⟩
  choose v hv using fun i : Fin k ↦ hsurj (w i)
  refine ⟨v, fun i j hij hrel ↦ hsep i j hij ?_, fun a ↦ ?_⟩
  · have hrel' : E.Rel 1 (φ.app 1 (v i)) (φ.app 1 (v j)) := hrel; rwa [hv i, hv j] at hrel'
  · obtain ⟨α, y, hsum, hrel⟩ := hcov (φ.app 1 a)
    obtain ⟨y', hy'⟩ := hex (fun i ↦ if α i then v i else M.zero 1)
    have hfun : (fun i ↦ φ.app 1 (if α i then v i else M.zero 1)) =
        (fun i ↦ if α i then w i else E.zero 1) := funext fun i ↦ by split_ifs <;> simp [hv i]
    have hy_eq : y = φ.app 1 y' := huniq _ y (φ.app 1 y') hsum (hfun ▸ hy'.map φ)
    refine ⟨α, y', hy', ?_⟩; change E.Rel 1 (φ.app 1 a) (φ.app 1 y'); exact hy_eq ▸ hrel

/-- Pullback invariance of $\dim_{\mathbb{S}}$ along a level-$1$ surjection. -/
theorem sDim_pullback_of_surjective {M : SModule.{u}} {E : GammaTolerance.{u}}
    (φ : M ⟶ E.toSModule) (hsurj : Function.Surjective (φ.app 1))
    (hex : ∀ {k : ℕ} (xs : Fin k → M.obj 1), ∃ y : M.obj 1, M.IsPartialSum xs y)
    (huniq : ∀ {k : ℕ} (xs : Fin k → E.obj 1) (y₁ y₂ : E.obj 1),
      E.toSModule.IsPartialSum xs y₁ → E.toSModule.IsPartialSum xs y₂ → y₁ = y₂) :
    sDim (pullbackGammaTolerance E φ) = sDim E := by
  simp only [sDim_def, hasSGeneratingDim_pullback_iff φ hsurj hex huniq]

private lemma emSModule_isPartialSum_unique {A : Type u} [AddCommMonoid A] {k : ℕ}
    {xs : Fin k → (emSModule A).obj 1} {y₁ y₂ : (emSModule A).obj 1}
    (h₁ : (emSModule A).IsPartialSum xs y₁) (h₂ : (emSModule A).IsPartialSum xs y₂) : y₁ = y₂ := by
  rw [emSModule_isPartialSum_iff] at h₁ h₂; funext r; rw [Subsingleton.elim r 0, h₁, h₂]

/-- Pullback invariance of $\dim_{\mathbb{S}}$ along a level-$1$ surjection
$\varphi : HA \longrightarrow E$ with $E \cong HB$. -/
theorem sDim_pullback_em {A B : Type u} [AddCommMonoid A] [AddCommMonoid B]
    (E : GammaTolerance.{u}) (e : E.toSModule ≅ emSModule B)
    (φ : emSModule A ⟶ E.toSModule) (hsurj : Function.Surjective (φ.app 1)) :
    sDim (pullbackGammaTolerance E φ) = sDim E :=
  sDim_pullback_of_surjective φ hsurj
    (fun xs ↦ ⟨fun _ ↦ ∑ i, xs i 0, (emSModule_isPartialSum_iff xs _).mpr rfl⟩)
    (fun _ y₁ y₂ h₁ h₂ ↦ by
      have heq := emSModule_isPartialSum_unique (h₁.map e.hom) (h₂.map e.hom)
      have hc : ∀ z : E.obj 1, e.inv.app 1 (e.hom.app 1 z) = z :=
        fun z ↦ congrArg (fun η : E.toSModule ⟶ E.toSModule ↦ η.app 1 z) e.hom_inv_id
      rw [← hc y₁, ← hc y₂, heq])

end TolerantSModules

/-! ### Section 4: Non-Vacuity and Negative Witnesses -/

section Witnesses

/-- Non-vacuity witness: level $1$ of $(H\mathbb{Z})_{[-1, 1]}$ is nontrivial. -/
instance instNontrivialSubsetSumIntOne :
    Nontrivial ((subsetSumSModule ℤ (Set.Icc (-1 : ℤ) 1) (by norm_num)).obj 1) := by
  let z₀ := (subsetSumObjOneEquiv (by norm_num : (0 : ℤ) ∈ Set.Icc (-1) 1)).symm ⟨0, by norm_num⟩
  let z₁ := (subsetSumObjOneEquiv (by norm_num : (0 : ℤ) ∈ Set.Icc (-1) 1)).symm ⟨1, by norm_num⟩
  refine ⟨⟨z₀, z₁, fun h ↦ ?_⟩⟩
  have h0 : (z₀.val : Fin 1 → ℤ) 0 = (z₁.val : Fin 1 → ℤ) 0 := congrFun (congrArg Subtype.val h) 0
  change (0 : ℤ) = 1 at h0; norm_num at h0

/-- Negative witness: $(1, 1) \in [-1, 1]^2 \setminus (H\mathbb{Z})_{[-1, 1]}(2_+)$. -/
theorem exists_not_mem_subsetSumSubSModule :
    ∃ a : Fin 2 → ℤ, (∀ i : Fin 2, a i ∈ Set.Icc (-1 : ℤ) 1) ∧
      a ∉ (subsetSumSubSModule ℤ (Set.Icc (-1 : ℤ) 1) (by norm_num)).carrier 2 := by
  refine ⟨fun _ ↦ 1, fun _ ↦ by norm_num, fun ha ↦ ?_⟩
  have hsum := ha Finset.univ
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    mul_one, Set.mem_Icc] at hsum
  linarith

/-- Non-vacuity computation: $\dim_{\mathbb{S}}(\mathbb{S}) = 1$. -/
theorem sDim_diag_sphereSModule : sDim (diagGammaTolerance.obj sphereSModule) = 1 := by
  rw [show (1 : ENat) = ((1 : ℕ) : ENat) from rfl, sDim_eq_coe_iff]
  refine ⟨⟨fun _ ↦ (1 : Fin 2), ?_⟩, fun k hk hgen ↦ ?_⟩
  · refine (diag_isSGeneratingFamily_iff sphereSModule
      (fun _ ↦ (1 : Fin 2))).mpr ⟨fun i j _ ↦ Subsingleton.elim i j, fun (x : Fin 2) ↦ ?_⟩
    rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨i, rfl⟩
    · exact ⟨fun _ ↦ false, (sphereSModule.isPartialSum_one_iff _ _).mpr rfl⟩
    · rw [Subsingleton.elim i 0]
      exact ⟨fun _ ↦ true, (sphereSModule.isPartialSum_one_iff _ _).mpr rfl⟩
  · have hk0 : k = 0 := Nat.lt_one_iff.mp hk; subst hk0
    have hdim0 : sDim (diagGammaTolerance.obj sphereSModule) = 0 :=
      le_antisymm ((sDim_le_coe_iff _ 0).mpr ⟨0, le_rfl, hgen⟩) bot_le
    exact (not_subsingleton_iff_nontrivial.mpr ⟨⟨(0 : Fin 2), (1 : Fin 2), Fin.zero_ne_one⟩⟩)
      ((sDim_diag_zero_iff sphereSModule).mp hdim0)

end Witnesses

end SegalGammaSet
