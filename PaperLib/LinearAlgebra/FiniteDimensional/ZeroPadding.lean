module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Lp.PiLp.Dual
import TauCeti.Analysis.Normed.Lp.PiLp.Lipschitz
import TauCeti.Analysis.Normed.Lp.PiLp.ModuleTopology
import TauCeti.Analysis.Normed.Lp.PiLp.Sign
import TauCeti.Analysis.Normed.Lp.PiLp.Submodule
import TauCeti.Analysis.Normed.Lp.PiLp.Topology
import TauCeti.LinearAlgebra.ExtendByZero

/-!
# Zero-Padding Dimension Augmentation

This module develops product-space, coordinate-space, and Euclidean $\ell_2$ zero-padding dimension
augmentation and prefix-retraction maps embedding low-dimensional domains into higher-dimensional
ambient spaces, establishing their bridges to `Function.ExtendByZero.linearMap` and
`LinearIsometry.piLpExtendByZero`, left-inverse retraction identities, supremum-seminorm and
Euclidean $\ell_2$-seminorm isometries, inner-product preservation, and augmented set
characterizations.

## Main declarations

- `Prod.zeroPad`, `Prod.zeroPadSet`: product-space zero-padding map $x \mapsto (x, 0)$ into
  $E \times F$ and augmented set $\{(x, z) \in E \times F \mid x \in D \wedge z = 0\}$, with
  component projections, injectivity, Cartesian-product and image characterizations
  (`Prod.zeroPadSet_eq_prod`, `Prod.zeroPadSet_eq_image_zeroPad`), and product supremum-seminorm
  preservation (`Prod.norm_zeroPad`).
- `Pi.IsZeroPaddedFrom`: tail-vanishing predicate on $\mathrm{Fin}\, n \to R$ asserting $y_j = 0$
  for all $j \ge m$, with zero, additive (`AddZeroClass`), and scalar-multiplication
  (`SMulZeroClass`) closure rules.
- `Pi.zeroPadLinearMap`, `Pi.augSet`: bundled $R$-linear coordinate zero-padding and
  prefix-extraction map $(\mathrm{Fin}\, m \to R) \to_R (\mathrm{Fin}\, n \to R)$, bridge to
  `Function.ExtendByZero.linearMap` along `Fin.castLE` (`Pi.zeroPadLinearMap_eq_extendByZero`),
  retraction and fixed-point characterizations, bilinear dot-product, sum-of-squares, squared
  coordinate seminorm, and supremum-seminorm preservation, and augmented set image characterization
  (`Pi.augSet_eq_image_zeroPadLinearMap`).
- `EuclideanSpace.zeroPadLinearMap`, `EuclideanSpace.zeroPadIsometry`: bundled $\mathbb{K}$-linear
  coordinate zero-padding and prefix-extraction map and, for $m \le n$, linear isometric embedding
  $\mathrm{EuclideanSpace}\, \mathbb{K}\, (\mathrm{Fin}\, m) \to_{\ell_2}
  \mathrm{EuclideanSpace}\, \mathbb{K}\, (\mathrm{Fin}\, n)$, bridged to
  `LinearIsometry.piLpExtendByZero` along `Fin.castLEEmb`
  (`EuclideanSpace.zeroPadIsometry_eq_piLpExtendByZero`), with left-inverse retraction,
  injectivity, $\ell_2$-seminorm preservation, and inner-product preservation.
-/

public section

namespace Prod

section Pointed

variable {E F : Type*} [Zero F]

variable (F) in
/-- For types $E$ and $F$ with $0 \in F$, `Prod.zeroPad` embeds $x \in E$ into $E \times F$ as the
zero-padded pair $(x, 0)$. -/
@[expose]
def zeroPad (x : E) : E × F := (x, 0)

variable (F) in
/-- Definitional unfolding of `Prod.zeroPad` sending $x \in E$ to $(x, 0) \in E \times F$. -/
theorem zeroPad_def (x : E) : zeroPad F x = (x, 0) := rfl

variable (F) in
/-- The first component of a product-space zero-padded pair `Prod.zeroPad` at $x \in E$ equals
$x$. -/
@[simp, grind =]
theorem zeroPad_fst (x : E) : (zeroPad F x).1 = x := rfl

variable (F) in
/-- The second component of a product-space zero-padded pair `Prod.zeroPad` at $x \in E$ equals
$0 \in F$. -/
@[simp, grind =]
theorem zeroPad_snd (x : E) : (zeroPad F x).2 = 0 := rfl

variable (E F) in
/-- Composing the first projection with `Prod.zeroPad` equals the identity map on $E$. -/
@[simp]
theorem fst_comp_zeroPad : Prod.fst ∘ (zeroPad F : E → E × F) = id := rfl

variable (F) in
/-- The product-space zero-padding map `Prod.zeroPad` is injective because the first projection is
a left inverse. -/
theorem zeroPad_injective : Function.Injective (zeroPad F : E → E × F) :=
  Function.LeftInverse.injective (zeroPad_fst F)

variable (F) in
/-- Given a subset $D \subseteq E$ and a type $F$ with $0 \in F$, `Prod.zeroPadSet` is the
product-space augmented set $\{(x, z) \in E \times F \mid x \in D \text{ and } z = 0\}$. -/
@[expose]
def zeroPadSet (D : Set E) : Set (E × F) := {z : E × F | z.1 ∈ D ∧ z.2 = 0}

variable (F) in
/-- Definitional unfolding of `Prod.zeroPadSet` as the set of pairs $(x, z) \in E \times F$ with
$x \in D$ and $z = 0$. -/
theorem zeroPadSet_def (D : Set E) : zeroPadSet F D = {z : E × F | z.1 ∈ D ∧ z.2 = 0} := rfl

/-- Membership in `Prod.zeroPadSet` holds if and only if the first component lies in $D$ and the
second component equals $0$. -/
@[simp, grind =]
theorem mem_zeroPadSet_iff {D : Set E} {z : E × F} :
    z ∈ zeroPadSet F D ↔ z.1 ∈ D ∧ z.2 = 0 := Iff.rfl

variable (F) in
/-- For any subset $D \subseteq E$, the product-space augmented set `Prod.zeroPadSet` equals the
Cartesian product $D \times \{0\}$. -/
theorem zeroPadSet_eq_prod (D : Set E) : zeroPadSet F D = D ×ˢ {(0 : F)} := by
  ext ⟨x, y⟩
  simp

/-- A product-space zero-padded pair `Prod.zeroPad` at $x \in E$ belongs to `Prod.zeroPadSet` if
and only if $x \in D$. -/
theorem zeroPad_mem_zeroPadSet_iff {D : Set E} {x : E} : zeroPad F x ∈ zeroPadSet F D ↔ x ∈ D := by
  simp

variable (F) in
/-- For any subset $D \subseteq E$, the product-space augmented set `Prod.zeroPadSet` coincides
with the image of $D$ under `Prod.zeroPad`. -/
theorem zeroPadSet_eq_image_zeroPad (D : Set E) : zeroPadSet F D = zeroPad F '' D := by
  ext ⟨x, y⟩
  simp only [mem_zeroPadSet_iff, Set.mem_image]
  constructor
  · rintro ⟨hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨a, ha, h⟩
    rw [zeroPad_def] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨ha, rfl⟩

end Pointed

section ZeroZero

variable {E : Type*} (F : Type*) [Zero E] [Zero F]

/-- For types $E$ and $F$ equipped with $0$, `Prod.zeroPad` sends $0 \in E$ to
$(0, 0) = 0 \in E \times F$. -/
@[simp, grind =]
theorem zeroPad_zero : zeroPad F (0 : E) = (0 : E × F) := rfl

end ZeroZero

section Normed

variable {E : Type*} (F : Type*) [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- On seminormed additive commutative groups $E$ and $F$ equipped with the product supremum
seminorm, `Prod.zeroPad` preserves seminorms: $\|(x, 0)\| = \|x\|$. -/
@[simp]
theorem norm_zeroPad (x : E) : ‖zeroPad F x‖ = ‖x‖ := by
  simp [zeroPad_def, Prod.norm_def]

end Normed

end Prod

namespace Pi

section Zero

variable {R : Type*} [Zero R] {m n : ℕ}

variable (m) in
/-- Given a type $R$ with $0 \in R$ and $m, n \in \mathbb{N}$, `Pi.IsZeroPaddedFrom` holds for a
tuple $y : \mathrm{Fin}\, n \to R$ when $y_j = 0$ for all coordinates $j \in \mathrm{Fin}\, n$
satisfying $m \le j$. -/
@[expose]
def IsZeroPaddedFrom (y : Fin n → R) : Prop := ∀ j : Fin n, m ≤ (j : ℕ) → y j = 0

variable (m) in
/-- Definitional unfolding of `Pi.IsZeroPaddedFrom` as vanishing on all coordinates $j \ge m$. -/
theorem isZeroPaddedFrom_def (y : Fin n → R) :
    IsZeroPaddedFrom m y = (∀ j : Fin n, m ≤ (j : ℕ) → y j = 0) := rfl

/-- Characterization of `Pi.IsZeroPaddedFrom`: a tuple $y : \mathrm{Fin}\, n \to R$ is zero-padded
above index $m$ if and only if $y_j = 0$ for all $j \in \mathrm{Fin}\, n$ with $m \le j$. -/
theorem isZeroPaddedFrom_iff {y : Fin n → R} :
    IsZeroPaddedFrom m y ↔ ∀ j : Fin n, m ≤ (j : ℕ) → y j = 0 := Iff.rfl

variable (m n) in
/-- The zero tuple in $\mathrm{Fin}\, n \to R$ vanishes above every index threshold $m$. -/
theorem isZeroPaddedFrom_zero : IsZeroPaddedFrom m (0 : Fin n → R) := fun _ _ ↦ rfl

end Zero

section AddZeroClass

variable {R : Type*} [AddZeroClass R] {m n : ℕ}

/-- Over any type $R$ equipped with `AddZeroClass`, `Pi.IsZeroPaddedFrom` is closed under
coordinatewise addition. -/
theorem isZeroPaddedFrom_add {y z : Fin n → R}
    (hy : IsZeroPaddedFrom m y) (hz : IsZeroPaddedFrom m z) : IsZeroPaddedFrom m (y + z) := by
  intro j hj
  simp [hy j hj, hz j hj]

end AddZeroClass

section SMulZeroClass

variable {S R : Type*} [Zero R] [SMulZeroClass S R] {m n : ℕ}

/-- Under any zero-preserving scalar action `SMulZeroClass S R`, `Pi.IsZeroPaddedFrom` is closed
under coordinatewise scalar multiplication by any $c \in S$. -/
theorem isZeroPaddedFrom_smul (c : S) {y : Fin n → R} (hy : IsZeroPaddedFrom m y) :
    IsZeroPaddedFrom m (c • y) := by
  intro j hj
  simp [hy j hj]

end SMulZeroClass

section Semiring

private lemma sum_zeroPad_subset {M : Type*} [AddCommMonoid M] {m n : ℕ} (hmn : m ≤ n)
    (f : Fin n → M) (hf : ∀ j : Fin n, m ≤ (j : ℕ) → f j = 0) :
    ∑ j : Fin n, f j = ∑ i : Fin m, f (Fin.castLEEmb hmn i) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.map (Fin.castLEEmb hmn) Finset.univ))]
  · exact Finset.sum_map _ (Fin.castLEEmb hmn) f
  · rintro j - hj
    have hge : m ≤ (j : ℕ) := by
      by_contra hlt
      push Not at hlt
      exact hj (Finset.mem_map.mpr ⟨⟨j, hlt⟩, Finset.mem_univ _, rfl⟩)
    exact hf j hge

variable {R : Type*} [Semiring R] {m n : ℕ}

variable (R m n) in
/-- Given a semiring $R$ and $m, n \in \mathbb{N}$, `Pi.zeroPadLinearMap` is the $R$-linear map
$(\mathrm{Fin}\, m \to R) \to_R (\mathrm{Fin}\, n \to R)$ sending $x$ to the tuple whose $j$-th
entry is $x_j$ for $j < m$ and $0$ for $j \ge m$. When $m \le n$ it zero-pads $x$ by $n - m$
trailing zeros; when $n \le m$ it extracts the length-$n$ coordinate prefix of $x$. -/
@[expose]
def zeroPadLinearMap : (Fin m → R) →ₗ[R] (Fin n → R) where
  toFun x j := if h : (j : ℕ) < m then x ⟨j, h⟩ else 0
  map_add' x y := by
    ext j
    by_cases hj : (j : ℕ) < m <;> simp [hj]
  map_smul' c x := by
    ext j
    by_cases hj : (j : ℕ) < m <;> simp [hj]

variable (m n) in
/-- Definitional evaluation of `Pi.zeroPadLinearMap` as a coordinate function on
$\mathrm{Fin}\, n$. -/
theorem zeroPadLinearMap_def (x : Fin m → R) :
    zeroPadLinearMap R m n x = fun j : Fin n ↦ if h : (j : ℕ) < m then x ⟨j, h⟩ else 0 := rfl

variable (m n) in
/-- Coordinatewise unfolding of `Pi.zeroPadLinearMap` at index $j \in \mathrm{Fin}\, n$. -/
theorem zeroPadLinearMap_apply (x : Fin m → R) (j : Fin n) :
    zeroPadLinearMap R m n x j = if h : (j : ℕ) < m then x ⟨j, h⟩ else 0 := rfl

/-- Evaluation of `Pi.zeroPadLinearMap` on active coordinates $j < m$. -/
@[simp, grind =]
theorem zeroPadLinearMap_apply_of_lt (x : Fin m → R) {j : Fin n} (hj : (j : ℕ) < m) :
    zeroPadLinearMap R m n x j = x ⟨j, hj⟩ := by
  simp [zeroPadLinearMap_apply, hj]

/-- Evaluation of `Pi.zeroPadLinearMap` on zero-padded coordinates $j \ge m$. -/
@[simp, grind =]
theorem zeroPadLinearMap_apply_of_le (x : Fin m → R) {j : Fin n} (hj : m ≤ (j : ℕ)) :
    zeroPadLinearMap R m n x j = 0 := by
  simp [zeroPadLinearMap_apply, not_lt.mpr hj]

variable (m n) in
/-- Every tuple in the image of `Pi.zeroPadLinearMap` vanishes on all coordinates $j \ge m$. -/
theorem isZeroPaddedFrom_zeroPadLinearMap (x : Fin m → R) :
    IsZeroPaddedFrom m (zeroPadLinearMap R m n x) := fun _ hj ↦ zeroPadLinearMap_apply_of_le x hj

/-- Re-padding the $m$-prefix of $y : \mathrm{Fin}\, n \to R$ via `Pi.zeroPadLinearMap` recovers
$y$ if and only if $y$ vanishes on all coordinates $j \ge m$. -/
theorem zeroPadLinearMap_comp_eq_self_iff_isZeroPaddedFrom {y : Fin n → R} :
    zeroPadLinearMap R m n (zeroPadLinearMap R n m y) = y ↔ IsZeroPaddedFrom m y := by
  constructor
  · intro h j hj
    rw [← h, zeroPadLinearMap_apply_of_le _ hj]
  · intro hy
    ext j
    rcases lt_or_ge (j : ℕ) m with hj | hj
    · simp [hj, j.isLt]
    · rw [zeroPadLinearMap_apply_of_le _ hj, hy j hj]

/-- When $m \le n$, `Pi.zeroPadLinearMap` coincides with the linear extension by zero
`Function.ExtendByZero.linearMap` along `Fin.castLE`. -/
theorem zeroPadLinearMap_eq_extendByZero (hmn : m ≤ n) :
    zeroPadLinearMap R m n = Function.ExtendByZero.linearMap R R (Fin.castLE hmn) := by
  refine LinearMap.ext fun x ↦ funext fun j ↦ ?_
  rcases lt_or_ge (j : ℕ) m with hj | hj
  · have hj_eq : Fin.castLE hmn ⟨j, hj⟩ = j := Fin.ext rfl
    rw [zeroPadLinearMap_apply_of_lt x hj]
    conv_rhs => rw [← hj_eq]
    exact (Function.ExtendByZero.linearMap_apply_of_injective R
      (Fin.castLE_injective hmn) x ⟨j, hj⟩).symm
  · rw [zeroPadLinearMap_apply_of_le x hj,
      Function.ExtendByZero.linearMap_apply_of_notMem_range R]
    rintro ⟨k, rfl⟩
    exact not_lt_of_ge hj k.isLt

/-- When $m \le n$, composing prefix extraction `Pi.zeroPadLinearMap` from $n$ to $m$ with
zero-padding from $m$ to $n$ equals the identity linear map on $\mathrm{Fin}\, m \to R$. -/
@[simp]
theorem zeroPadLinearMap_comp_of_le (hmn : m ≤ n) :
    (zeroPadLinearMap R n m).comp (zeroPadLinearMap R m n) = LinearMap.id := by
  ext i j
  have hjn : (j : ℕ) < n := lt_of_lt_of_le j.isLt hmn
  simp [hjn, j.isLt]

/-- When $m \le n$, extracting the first $m$ coordinates via `Pi.zeroPadLinearMap` is a pointwise
left inverse to zero-padding from $m$ to $n$. -/
@[simp]
theorem zeroPadLinearMap_zeroPadLinearMap (hmn : m ≤ n) (x : Fin m → R) :
    zeroPadLinearMap R n m (zeroPadLinearMap R m n x) = x :=
  DFunLike.congr_fun (zeroPadLinearMap_comp_of_le (R := R) hmn) x

/-- When $m \le n$, the coordinate zero-padding map `Pi.zeroPadLinearMap` from
$\mathrm{Fin}\, m \to R$ to $\mathrm{Fin}\, n \to R$ is injective. -/
theorem zeroPadLinearMap_injective (hmn : m ≤ n) : Function.Injective (zeroPadLinearMap R m n) :=
  Function.LeftInverse.injective (zeroPadLinearMap_zeroPadLinearMap (R := R) hmn)

/-- When $m \le n$, `Pi.zeroPadLinearMap` preserves the standard bilinear dot product over any
semiring $R$. -/
@[simp]
theorem dotProduct_zeroPadLinearMap (hmn : m ≤ n) (x y : Fin m → R) :
    dotProduct (zeroPadLinearMap R m n x) (zeroPadLinearMap R m n y) = dotProduct x y := by
  simp only [dotProduct]
  rw [sum_zeroPad_subset hmn]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.castLEEmb, i.isLt]
  · intro j hj
    simp [zeroPadLinearMap_apply_of_le x hj]

/-- When $m \le n$, `Pi.zeroPadLinearMap` preserves the sum of squared coordinates over any
semiring $R$. -/
@[simp]
theorem sum_sq_zeroPadLinearMap (hmn : m ≤ n) (x : Fin m → R) :
    ∑ j : Fin n, (zeroPadLinearMap R m n x j) ^ 2 = ∑ i : Fin m, (x i) ^ 2 := by
  simpa [dotProduct, sq] using dotProduct_zeroPadLinearMap hmn x x

variable (n) in
/-- Given $m, n \in \mathbb{N}$ and a subset $D \subseteq (\mathrm{Fin}\, m \to R)$, `Pi.augSet` is
the coordinate-space augmented set consisting of all $y : \mathrm{Fin}\, n \to R$ whose $m$-prefix
lies in $D$ and whose coordinates $j \ge m$ vanish. -/
@[expose]
def augSet (D : Set (Fin m → R)) : Set (Fin n → R) :=
  {y : Fin n → R | zeroPadLinearMap R n m y ∈ D ∧ IsZeroPaddedFrom m y}

variable (n) in
/-- Definitional unfolding of `Pi.augSet` as the set of tuples $y : \mathrm{Fin}\, n \to R$ whose
$m$-prefix lies in $D$ and that satisfy `Pi.IsZeroPaddedFrom` at threshold $m$. -/
theorem augSet_def (D : Set (Fin m → R)) :
    augSet n D = {y : Fin n → R | zeroPadLinearMap R n m y ∈ D ∧ IsZeroPaddedFrom m y} := rfl

/-- Membership in `Pi.augSet` holds if and only if the $m$-prefix lies in $D$ and the tuple
satisfies `Pi.IsZeroPaddedFrom` at threshold $m$. -/
@[simp, grind =]
theorem mem_augSet_iff {D : Set (Fin m → R)} {y : Fin n → R} :
    y ∈ augSet n D ↔ zeroPadLinearMap R n m y ∈ D ∧ IsZeroPaddedFrom m y := Iff.rfl

/-- When $m \le n$, the zero-padded tuple of $x$ belongs to `Pi.augSet` if and only if $x \in D$. -/
theorem zeroPadLinearMap_mem_augSet_iff (hmn : m ≤ n) {D : Set (Fin m → R)} {x : Fin m → R} :
    zeroPadLinearMap R m n x ∈ augSet n D ↔ x ∈ D := by
  rw [mem_augSet_iff, zeroPadLinearMap_zeroPadLinearMap hmn]
  exact and_iff_left (isZeroPaddedFrom_zeroPadLinearMap m n x)

/-- When $m \le n$, `Pi.augSet` coincides with the image of $D$ under `Pi.zeroPadLinearMap`. -/
theorem augSet_eq_image_zeroPadLinearMap (hmn : m ≤ n) (D : Set (Fin m → R)) :
    augSet n D = zeroPadLinearMap R m n '' D := by
  ext y
  simp only [mem_augSet_iff, Set.mem_image]
  constructor
  · rintro ⟨hyD, hy0⟩
    exact ⟨zeroPadLinearMap R n m y, hyD,
      zeroPadLinearMap_comp_eq_self_iff_isZeroPaddedFrom.mpr hy0⟩
  · rintro ⟨x, hxD, rfl⟩
    exact ⟨by rwa [zeroPadLinearMap_zeroPadLinearMap hmn],
      isZeroPaddedFrom_zeroPadLinearMap m n x⟩

end Semiring

section Norm

variable {𝕜 : Type*} [SeminormedRing 𝕜] {m n : ℕ}

/-- Over any seminormed ring $\mathbb{K}$, when $m \le n$, `Pi.zeroPadLinearMap` preserves the sum
of squared coordinate seminorms $\sum_j \|x_j\|^2$. -/
@[simp]
theorem sum_norm_sq_zeroPadLinearMap (hmn : m ≤ n) (x : Fin m → 𝕜) :
    ∑ j : Fin n, ‖zeroPadLinearMap 𝕜 m n x j‖ ^ 2 = ∑ i : Fin m, ‖x i‖ ^ 2 := by
  rw [sum_zeroPad_subset hmn]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.castLEEmb, i.isLt]
  · intro j hj
    simp [zeroPadLinearMap_apply_of_le x hj]

/-- Over any seminormed ring $\mathbb{K}$, when $m \le n$, `Pi.zeroPadLinearMap` preserves the
supremum ($\ell_\infty$) seminorm on $\mathrm{Fin}\, m \to \mathbb{K}$. -/
@[simp]
theorem norm_zeroPadLinearMap (hmn : m ≤ n) (x : Fin m → 𝕜) : ‖zeroPadLinearMap 𝕜 m n x‖ = ‖x‖ := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
    intro j
    rcases lt_or_ge (j : ℕ) m with hj | hj
    · rw [zeroPadLinearMap_apply_of_lt x hj]
      exact norm_le_pi_norm x ⟨j, hj⟩
    · rw [zeroPadLinearMap_apply_of_le x hj, norm_zero]
      exact norm_nonneg x
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (zeroPadLinearMap 𝕜 m n x))]
    intro i
    have hin : (i : ℕ) < n := lt_of_lt_of_le i.isLt hmn
    simpa [zeroPadLinearMap_apply, i.isLt] using
      norm_le_pi_norm (zeroPadLinearMap 𝕜 m n x) ⟨i, hin⟩

end Norm

end Pi

namespace EuclideanSpace

section LinearMap

variable {𝕜 : Type*} [Ring 𝕜] {m n : ℕ}

variable (𝕜 m n) in
/-- Over any ring $\mathbb{K}$, `EuclideanSpace.zeroPadLinearMap` is the bundled
$\mathbb{K}$-linear coordinate zero-padding and prefix-extraction map between
$\mathrm{EuclideanSpace}\, \mathbb{K}\, (\mathrm{Fin}\, m)$ and
$\mathrm{EuclideanSpace}\, \mathbb{K}\, (\mathrm{Fin}\, n)$. -/
@[expose]
def zeroPadLinearMap : EuclideanSpace 𝕜 (Fin m) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n) :=
  (WithLp.linearEquiv 2 𝕜 (Fin n → 𝕜)).symm.toLinearMap.comp
    ((Pi.zeroPadLinearMap 𝕜 m n).comp (WithLp.linearEquiv 2 𝕜 (Fin m → 𝕜)).toLinearMap)

variable (𝕜 m n) in
/-- Definitional unfolding of `EuclideanSpace.zeroPadLinearMap` as `Pi.zeroPadLinearMap` conjugated
by `WithLp.linearEquiv`. -/
theorem zeroPadLinearMap_def :
    zeroPadLinearMap 𝕜 m n =
      (WithLp.linearEquiv 2 𝕜 (Fin n → 𝕜)).symm.toLinearMap.comp
        ((Pi.zeroPadLinearMap 𝕜 m n).comp (WithLp.linearEquiv 2 𝕜 (Fin m → 𝕜)).toLinearMap) := rfl

variable (m n) in
/-- Underlying coordinate tuple of `EuclideanSpace.zeroPadLinearMap` via `Pi.zeroPadLinearMap`. -/
@[simp, grind =]
theorem ofLp_zeroPadLinearMap (x : EuclideanSpace 𝕜 (Fin m)) :
    (zeroPadLinearMap 𝕜 m n x).ofLp = Pi.zeroPadLinearMap 𝕜 m n x.ofLp := rfl

/-- Evaluation of `EuclideanSpace.zeroPadLinearMap` on active coordinates $j < m$. -/
theorem zeroPadLinearMap_apply_of_lt (x : EuclideanSpace 𝕜 (Fin m)) {j : Fin n}
    (hj : (j : ℕ) < m) : zeroPadLinearMap 𝕜 m n x j = x ⟨j, hj⟩ :=
  Pi.zeroPadLinearMap_apply_of_lt x.ofLp hj

/-- Evaluation of `EuclideanSpace.zeroPadLinearMap` on zero-padded coordinates $j \ge m$. -/
theorem zeroPadLinearMap_apply_of_le (x : EuclideanSpace 𝕜 (Fin m)) {j : Fin n}
    (hj : m ≤ (j : ℕ)) : zeroPadLinearMap 𝕜 m n x j = 0 := Pi.zeroPadLinearMap_apply_of_le x.ofLp hj

/-- When $m \le n$, composing Euclidean prefix extraction `EuclideanSpace.zeroPadLinearMap` from
$n$ to $m$ with zero-padding from $m$ to $n$ equals the identity linear map on
$\mathrm{EuclideanSpace}\, \mathbb{K}\, (\mathrm{Fin}\, m)$. -/
@[simp]
theorem zeroPadLinearMap_comp_of_le (hmn : m ≤ n) :
    (zeroPadLinearMap 𝕜 n m).comp (zeroPadLinearMap 𝕜 m n) = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  ext i
  exact congr_fun (Pi.zeroPadLinearMap_zeroPadLinearMap hmn x.ofLp) i

/-- When $m \le n$, applying Euclidean prefix extraction `EuclideanSpace.zeroPadLinearMap` from $n$
to $m$ is a pointwise left inverse to `EuclideanSpace.zeroPadLinearMap` from $m$ to $n$. -/
@[simp, grind =]
theorem zeroPadLinearMap_zeroPadLinearMap (hmn : m ≤ n) (x : EuclideanSpace 𝕜 (Fin m)) :
    zeroPadLinearMap 𝕜 n m (zeroPadLinearMap 𝕜 m n x) = x :=
  DFunLike.congr_fun (zeroPadLinearMap_comp_of_le (𝕜 := 𝕜) hmn) x

/-- Over any ring $\mathbb{K}$, when $m \le n$, `EuclideanSpace.zeroPadLinearMap` from
$\mathrm{EuclideanSpace}\, \mathbb{K}\, (\mathrm{Fin}\, m)$ to
$\mathrm{EuclideanSpace}\, \mathbb{K}\, (\mathrm{Fin}\, n)$ is injective. -/
theorem zeroPadLinearMap_injective (hmn : m ≤ n) :
    Function.Injective (zeroPadLinearMap 𝕜 m n) :=
  Function.LeftInverse.injective (zeroPadLinearMap_zeroPadLinearMap (𝕜 := 𝕜) hmn)

end LinearMap

section Isometry

variable {𝕜 : Type*} [SeminormedRing 𝕜] {m n : ℕ}

variable (𝕜) in
/-- Over any seminormed ring $\mathbb{K}$, when $m \le n$, `EuclideanSpace.zeroPadIsometry` embeds
$\mathrm{EuclideanSpace}\, \mathbb{K}\, (\mathrm{Fin}\, m)$ linearly and isometrically into
$\mathrm{EuclideanSpace}\, \mathbb{K}\, (\mathrm{Fin}\, n)$ with respect to the $\ell_2$-seminorm
by appending $n - m$ zero coordinates. -/
@[expose]
noncomputable def zeroPadIsometry (hmn : m ≤ n) :
    EuclideanSpace 𝕜 (Fin m) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin n) where
  toLinearMap := zeroPadLinearMap 𝕜 m n
  norm_map' x := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    exact congrArg Real.sqrt (Pi.sum_norm_sq_zeroPadLinearMap hmn x.ofLp)

/-- Definitional evaluation of `EuclideanSpace.zeroPadIsometry` as
`EuclideanSpace.zeroPadLinearMap`. -/
theorem zeroPadIsometry_def (hmn : m ≤ n) (x : EuclideanSpace 𝕜 (Fin m)) :
    zeroPadIsometry 𝕜 hmn x = zeroPadLinearMap 𝕜 m n x := rfl

/-- Underlying coordinate tuple of `EuclideanSpace.zeroPadIsometry` via `Pi.zeroPadLinearMap`. -/
@[simp, grind =]
theorem ofLp_zeroPadIsometry (hmn : m ≤ n) (x : EuclideanSpace 𝕜 (Fin m)) :
    (zeroPadIsometry 𝕜 hmn x).ofLp = Pi.zeroPadLinearMap 𝕜 m n x.ofLp := rfl

/-- The underlying $\mathbb{K}$-linear map of `EuclideanSpace.zeroPadIsometry` is
`EuclideanSpace.zeroPadLinearMap`. -/
@[simp, grind =]
theorem zeroPadIsometry_toLinearMap (hmn : m ≤ n) :
    (zeroPadIsometry 𝕜 hmn).toLinearMap = zeroPadLinearMap 𝕜 m n := rfl

/-- When $m \le n$, `EuclideanSpace.zeroPadIsometry` coincides with
`LinearIsometry.piLpExtendByZero` along `Fin.castLEEmb`. -/
theorem zeroPadIsometry_eq_piLpExtendByZero (hmn : m ≤ n) :
    zeroPadIsometry 𝕜 hmn = LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 (Fin.castLEEmb hmn) := by
  ext x j
  rw [LinearIsometry.piLpExtendByZero_castLEEmb_apply]
  rfl

/-- Evaluation of `EuclideanSpace.zeroPadIsometry` on active coordinates $j < m$. -/
theorem zeroPadIsometry_apply_of_lt (hmn : m ≤ n) (x : EuclideanSpace 𝕜 (Fin m)) {j : Fin n}
    (hj : (j : ℕ) < m) : zeroPadIsometry 𝕜 hmn x j = x ⟨j, hj⟩ :=
  Pi.zeroPadLinearMap_apply_of_lt x.ofLp hj

/-- Evaluation of `EuclideanSpace.zeroPadIsometry` on zero-padded coordinates $j \ge m$. -/
theorem zeroPadIsometry_apply_of_le (hmn : m ≤ n) (x : EuclideanSpace 𝕜 (Fin m)) {j : Fin n}
    (hj : m ≤ (j : ℕ)) : zeroPadIsometry 𝕜 hmn x j = 0 := Pi.zeroPadLinearMap_apply_of_le x.ofLp hj

/-- When $m \le n$, applying the Euclidean prefix projection `EuclideanSpace.zeroPadLinearMap` from
$n$ to $m$ is a left inverse to `EuclideanSpace.zeroPadIsometry`. -/
@[simp, grind =]
theorem zeroPadLinearMap_zeroPadIsometry (hmn : m ≤ n) (x : EuclideanSpace 𝕜 (Fin m)) :
    zeroPadLinearMap 𝕜 n m (zeroPadIsometry 𝕜 hmn x) = x := by
  ext i
  exact congr_fun (Pi.zeroPadLinearMap_zeroPadLinearMap hmn x.ofLp) i

/-- Over any seminormed ring $\mathbb{K}$, when $m \le n$, the Euclidean zero-padding linear
isometry `EuclideanSpace.zeroPadIsometry` is injective. -/
theorem zeroPadIsometry_injective (hmn : m ≤ n) : Function.Injective (zeroPadIsometry 𝕜 hmn) :=
  Function.LeftInverse.injective (zeroPadLinearMap_zeroPadIsometry (𝕜 := 𝕜) hmn)

/-- Over any seminormed ring $\mathbb{K}$, when $m \le n$, `EuclideanSpace.zeroPadIsometry`
preserves the $\ell_2$-seminorm. -/
theorem norm_zeroPadIsometry (hmn : m ≤ n) (x : EuclideanSpace 𝕜 (Fin m)) :
    ‖zeroPadIsometry 𝕜 hmn x‖ = ‖x‖ := (zeroPadIsometry 𝕜 hmn).norm_map x

end Isometry

section InnerProduct

variable {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}

/-- Over $\mathbb{K}$ satisfying `RCLike`, when $m \le n$, `EuclideanSpace.zeroPadIsometry`
preserves the Euclidean inner product. -/
theorem inner_zeroPadIsometry (hmn : m ≤ n) (x y : EuclideanSpace 𝕜 (Fin m)) :
    inner 𝕜 (zeroPadIsometry 𝕜 hmn x) (zeroPadIsometry 𝕜 hmn y) = inner 𝕜 x y :=
  (zeroPadIsometry 𝕜 hmn).inner_map_map x y

end InnerProduct

end EuclideanSpace
