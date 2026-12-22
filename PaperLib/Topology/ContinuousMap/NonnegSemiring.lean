module

public import PaperLib.Topology.Compactification.Realcompact
public import PaperLib.Topology.ContinuousMap.CTypeRing
public import Mathlib.Topology.Instances.NNReal.Lemmas

import Mathlib.Topology.ContinuousMap.Units

/-!
# The Semiring $C_+(X)$ of Nonnegative Continuous Functions and Realcompact Rigidity

This module develops the ideal theory and isomorphism classification of the commutative semiring
$C_+(X) := C(X, \mathbb{R}_{\ge 0})$ of continuous nonnegative real-valued functions on an
arbitrary topological space $X$:

1. **Embedding, zero sets, units, and difference generation**: the canonical injective semiring
   homomorphism `ContinuousMap.nnrealToRealHom : C(X, ℝ≥0) →+* C(X, ℝ)`, the equivalence with
   `ContinuousMap.nonnegSubsemiring X`, zero sets `ContinuousMap.nnrealZeroSet`, the unit
   characterization `IsUnit f ↔ ∀ x, f x ≠ 0` on $C_+(X)$, square-root representation
   $f = (\sqrt{f})^2$, and the Jordan decomposition $h = h^+ - (-h)^+$ generating $C(X, \mathbb{R})$
   as the ring of differences of $C_+(X)$.
2. **Vechtomov's ideal correspondence and the Gelfand property of $C_+(X)$**: order-convexity of
   prime ideals in $C_+(X)$, primality of every maximal ideal in $C_+(X)$, exact bijections between
   prime (respectively, maximal) ideals of $C(X, \mathbb{R})$ and those of $C_+(X)$ via
   `Ideal.comap nnrealToRealHom`, and uniqueness of the maximal ideal containing any prime ideal of
   $C_+(X)$.
3. **Stone--Čech characterization of maximal ideals**: on any Tychonoff space $X$, the maximal
   ideals of $C(X, \mathbb{R})$ and $C_+(X)$ are precisely the ideals $M^p$ and $M_+^p$ ($p \in
   \beta X$) of functions whose zero sets contain $p$ in their Stone--Čech closure.
4. **Hewitt's and Ray's isomorphism theorems**: for any spaces $X$ and $Y$, ring isomorphisms
   $C(X, \mathbb{R}) \simeq+* C(Y, \mathbb{R})$ correspond bijectively to semiring isomorphisms
   $C_+(X) \simeq+* C_+(Y)$; for realcompact spaces $X$ and $Y$, homeomorphism
   $X \simeq_{\mathrm{t}} Y$ is equivalent to $C(X, \mathbb{R}) \simeq+* C(Y, \mathbb{R})$
   (Hewitt) and to $C_+(X) \simeq+* C_+(Y)$ (Ray), illustrated by positive and negative witnesses
   on $\mathbb{R}$ and $[0, 1]$.

## Main declarations

- `ContinuousMap.nnrealToRealHom`, `ContinuousMap.nonnegSubsemiring`,
  `ContinuousMap.nnrealRingEquivNonnegSubsemiring`, `ContinuousMap.nnrealZeroSet`,
  `ContinuousMap.isUnit_nnreal_iff_forall_ne_zero`, `ContinuousMap.nnrealSqrt`,
  `ContinuousMap.posPartNNReal`, `ContinuousMap.absToNNReal`.
- `ContinuousMap.isPrime_comap_nnrealToRealHom`,
  `ContinuousMap.existsUnique_isPrime_comap_nnrealToRealHom`,
  `ContinuousMap.isMaximal_comap_nnrealToRealHom`,
  `ContinuousMap.existsUnique_isMaximal_comap_nnrealToRealHom`,
  `ContinuousMap.existsUnique_isMaximal_ge_of_isPrime_nnreal`.
- `ContinuousMap.stoneCechMaximalIdeal`, `ContinuousMap.isMaximal_stoneCechMaximalIdeal`,
  `ContinuousMap.existsUnique_eq_stoneCechMaximalIdeal`,
  `ContinuousMap.stoneCechNonnegMaximalIdeal`,
  `ContinuousMap.isMaximal_stoneCechNonnegMaximalIdeal`,
  `ContinuousMap.existsUnique_eq_stoneCechNonnegMaximalIdeal`.
- `ContinuousMap.ringEquivToNNReal`, `ContinuousMap.nnrealEquivToRing`,
  `ContinuousMap.existsUnique_point_of_ringHom_of_isRealcompact`,
  `ContinuousMap.continuous_of_eval_ringHom`,
  `ContinuousMap.homeomorphOfRealRingEquiv`, `ContinuousMap.homeomorphOfNNRealRingEquiv`,
  `ContinuousMap.nonempty_homeomorph_iff_nonempty_realRingEquiv`,
  `ContinuousMap.nonempty_homeomorph_iff_nonempty_nnrealRingEquiv`,
  `ContinuousMap.not_nonempty_nnrealRingEquiv_real_Icc`.

## References

* Soumi Basu, Bedanta Bose, *Zero-Set Intersection Graph On C+(X)*, arXiv:2407.08235 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

universe u v

namespace ContinuousMap

/-! ### 1. The semiring $C(X, \mathbb{R}_{\ge 0})$, zero sets, units, and difference generation -/

section NonnegBasic

variable {X : Type*} [TopologicalSpace X]

/-- The canonical injective semiring homomorphism $C(X, \mathbb{R}_{\ge 0}) \to+* C(X, \mathbb{R})$
induced by inclusion $\mathbb{R}_{\ge 0} \hookrightarrow \mathbb{R}$. -/
def nnrealToRealHom : C(X, ℝ≥0) →+* C(X, ℝ) where
  toFun f := ⟨fun x ↦ (f x : ℝ), NNReal.continuous_coe.comp f.continuous⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `ContinuousMap.nnrealToRealHom`. -/
lemma nnrealToRealHom_def (f : C(X, ℝ≥0)) (x : X) :
    nnrealToRealHom f x = (f x : ℝ) :=
  rfl

/-- Pointwise evaluation of `ContinuousMap.nnrealToRealHom`. -/
@[simp, grind =]
theorem nnrealToRealHom_apply (f : C(X, ℝ≥0)) (x : X) :
    nnrealToRealHom f x = (f x : ℝ) :=
  rfl

/-- Injectivity of `ContinuousMap.nnrealToRealHom`. -/
theorem nnrealToRealHom_injective : Function.Injective (nnrealToRealHom (X := X)) := by
  intro f g h
  ext x
  exact congrArg (fun k : C(X, ℝ) ↦ k x) h

/-- Every function in the range of `nnrealToRealHom` is pointwise nonnegative. -/
theorem nnrealToRealHom_nonneg (f : C(X, ℝ≥0)) (x : X) : 0 ≤ nnrealToRealHom f x :=
  (f x).val_nonneg

variable (X) in
/-- The subsemiring $\{f \in C(X, \mathbb{R}) \mid \forall x,\, 0 \le f(x)\}$ of
$C(X, \mathbb{R})$. -/
def nonnegSubsemiring : Subsemiring C(X, ℝ) where
  carrier := {f : C(X, ℝ) | ∀ x : X, 0 ≤ f x}
  zero_mem' _ := le_rfl
  one_mem' _ := zero_le_one
  add_mem' hf hg x := add_nonneg (hf x) (hg x)
  mul_mem' hf hg x := mul_nonneg (hf x) (hg x)

/-- Definitional unfolding of `ContinuousMap.nonnegSubsemiring`. -/
lemma nonnegSubsemiring_def :
    (nonnegSubsemiring X : Set C(X, ℝ)) = {f : C(X, ℝ) | ∀ x : X, 0 ≤ f x} :=
  rfl

/-- Membership characterization for `ContinuousMap.nonnegSubsemiring`. -/
@[simp, grind =]
theorem mem_nonnegSubsemiring_iff {f : C(X, ℝ)} :
    f ∈ nonnegSubsemiring X ↔ ∀ x : X, 0 ≤ f x :=
  Iff.rfl

variable (X) in
/-- Canonical semiring isomorphism
$C(X, \mathbb{R}_{\ge 0}) \simeq+* C_+(X) \le C(X, \mathbb{R})$. -/
def nnrealRingEquivNonnegSubsemiring : C(X, ℝ≥0) ≃+* nonnegSubsemiring X where
  toFun f := ⟨nnrealToRealHom f, fun x ↦ (f x).val_nonneg⟩
  invFun f := ⟨fun x ↦ ⟨f.val x, f.property x⟩, f.val.continuous.nonnegMk _⟩
  left_inv f := by ext x; rfl
  right_inv f := by ext x; rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Pointwise evaluation of `ContinuousMap.nnrealRingEquivNonnegSubsemiring`. -/
@[simp, grind =]
theorem nnrealRingEquivNonnegSubsemiring_apply (f : C(X, ℝ≥0)) (x : X) :
    (nnrealRingEquivNonnegSubsemiring X f : C(X, ℝ)) x = (f x : ℝ) :=
  rfl

/-- Pointwise evaluation of `(ContinuousMap.nnrealRingEquivNonnegSubsemiring X).symm`. -/
@[simp, grind =]
theorem nnrealRingEquivNonnegSubsemiring_symm_apply (f : nonnegSubsemiring X) (x : X) :
    ((nnrealRingEquivNonnegSubsemiring X).symm f x : ℝ) = f.val x :=
  rfl

/-- The zero set $Z_+(f) := f^{-1}(\{0\})$ of a nonnegative continuous function
$f \in C(X, \mathbb{R}_{\ge 0})$. -/
def nnrealZeroSet (f : C(X, ℝ≥0)) : Set X := f ⁻¹' {0}

/-- Definitional unfolding of `ContinuousMap.nnrealZeroSet`. -/
lemma nnrealZeroSet_def (f : C(X, ℝ≥0)) : f.nnrealZeroSet = f ⁻¹' {0} :=
  rfl

/-- Membership characterization for `ContinuousMap.nnrealZeroSet`. -/
@[simp, grind =]
theorem mem_nnrealZeroSet_iff {f : C(X, ℝ≥0)} {x : X} : x ∈ f.nnrealZeroSet ↔ f x = 0 :=
  Iff.rfl

/-- `nnrealZeroSet f` coincides with `(nnrealToRealHom f).zeroSet`. -/
@[simp, grind =]
theorem zeroSet_nnrealToRealHom (f : C(X, ℝ≥0)) :
    (nnrealToRealHom f).zeroSet = f.nnrealZeroSet := by
  ext x
  simp [NNReal.coe_eq_zero]

/-- Every zero set `f.nnrealZeroSet` is closed in $X$. -/
theorem isClosed_nnrealZeroSet (f : C(X, ℝ≥0)) : IsClosed f.nnrealZeroSet :=
  isClosed_singleton.preimage f.continuous

/-- The zero set of a sum in $C(X, \mathbb{R}_{\ge 0})$ is the intersection of the zero sets. -/
@[simp, grind =]
theorem nnrealZeroSet_add (f g : C(X, ℝ≥0)) :
    (f + g).nnrealZeroSet = f.nnrealZeroSet ∩ g.nnrealZeroSet := by
  ext x
  simp [add_eq_zero]

/-- The zero set of a product in $C(X, \mathbb{R}_{\ge 0})$ is the union of the zero sets. -/
@[simp, grind =]
theorem nnrealZeroSet_mul (f g : C(X, ℝ≥0)) :
    (f * g).nnrealZeroSet = f.nnrealZeroSet ∪ g.nnrealZeroSet := by
  ext x
  simp [mul_eq_zero]

/-- An element $f \in C(X, \mathbb{R}_{\ge 0})$ is a unit iff it vanishes nowhere on $X$. -/
theorem isUnit_nnreal_iff_forall_ne_zero (f : C(X, ℝ≥0)) : IsUnit f ↔ ∀ x : X, f x ≠ 0 := by
  refine ⟨fun hf x hx ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := hf
    have h1 := congrArg (fun k : C(X, ℝ≥0) ↦ k x) u.mul_inv
    simp only [FunLike.coe_mul, Pi.mul_apply, FunLike.coe_one, Pi.one_apply] at h1
    rw [hx, zero_mul] at h1
    exact zero_ne_one h1
  · have hcont : Continuous fun x : X ↦ (f x)⁻¹ := f.continuous.inv₀ h
    refine isUnit_iff_exists_inv.mpr ⟨⟨fun x ↦ (f x)⁻¹, hcont⟩, ?_⟩
    ext x
    exact mul_inv_cancel₀ (NNReal.coe_ne_zero.mpr (h x))

/-- An element $f \in C(X, \mathbb{R}_{\ge 0})$ is a unit iff its zero set is empty. -/
theorem isUnit_nnreal_iff_nnrealZeroSet_eq_empty (f : C(X, ℝ≥0)) :
    IsUnit f ↔ f.nnrealZeroSet = ∅ := by
  rw [isUnit_nnreal_iff_forall_ne_zero, Set.eq_empty_iff_forall_notMem]
  rfl

/-- An element $f \in C(X, \mathbb{R})$ is a unit iff its zero set is empty. -/
theorem isUnit_iff_zeroSet_eq_empty (f : C(X, ℝ)) : IsUnit f ↔ f.zeroSet = ∅ := by
  rw [ContinuousMap.isUnit_iff_forall_ne_zero, Set.eq_empty_iff_forall_notMem]
  rfl

/-- An element $f \in C(X, \mathbb{R}_{\ge 0})$ is a unit iff `nnrealToRealHom f` is a unit. -/
theorem isUnit_nnrealToRealHom_iff (f : C(X, ℝ≥0)) :
    IsUnit (nnrealToRealHom f) ↔ IsUnit f := by
  rw [isUnit_iff_zeroSet_eq_empty, zeroSet_nnrealToRealHom,
    isUnit_nnreal_iff_nnrealZeroSet_eq_empty]

/-- Pointwise square root $\sqrt{f} \in C(X, \mathbb{R}_{\ge 0})$ of
$f \in C(X, \mathbb{R}_{\ge 0})$. -/
noncomputable def nnrealSqrt (f : C(X, ℝ≥0)) : C(X, ℝ≥0) :=
  ⟨fun x ↦ NNReal.sqrt (f x), NNReal.continuous_sqrt.comp f.continuous⟩

/-- Evaluation of `ContinuousMap.nnrealSqrt`. -/
@[simp, grind =]
theorem nnrealSqrt_apply (f : C(X, ℝ≥0)) (x : X) : f.nnrealSqrt x = NNReal.sqrt (f x) :=
  rfl

/-- Every $f \in C(X, \mathbb{R}_{\ge 0})$ is a square: $(\sqrt{f})^2 = f$. -/
@[simp, grind =]
theorem nnrealSqrt_sq (f : C(X, ℝ≥0)) : f.nnrealSqrt ^ 2 = f := by
  ext x
  simp [sq]

/-- Positive part $h^+ := \max(h, 0) \in C(X, \mathbb{R}_{\ge 0})$ of $h \in C(X, \mathbb{R})$. -/
def posPartNNReal (h : C(X, ℝ)) : C(X, ℝ≥0) :=
  ⟨fun x ↦ Real.toNNReal (h x), continuous_real_toNNReal.comp h.continuous⟩

/-- Evaluation of `ContinuousMap.posPartNNReal`. -/
@[simp, grind =]
theorem posPartNNReal_apply (h : C(X, ℝ)) (x : X) :
    h.posPartNNReal x = Real.toNNReal (h x) :=
  rfl

/-- Jordan decomposition $h = \iota(h^+) - \iota((-h)^+)$ generating $C(X, \mathbb{R})$ as the
ring of differences of $C(X, \mathbb{R}_{\ge 0})$. -/
theorem posPartNNReal_sub_neg (h : C(X, ℝ)) :
    nnrealToRealHom h.posPartNNReal - nnrealToRealHom (-h).posPartNNReal = h := by
  ext x
  simp [max_zero_sub_max_neg_zero_eq_self]

/-- Orthogonality of positive and negative parts in $C(X, \mathbb{R}_{\ge 0})$:
$h^+ \cdot (-h)^+ = 0$. -/
@[simp]
theorem posPartNNReal_mul_neg (h : C(X, ℝ)) : h.posPartNNReal * (-h).posPartNNReal = 0 := by
  ext x
  simp only [mul_apply, posPartNNReal_apply, neg_apply, zero_apply]
  rcases le_total (h x) 0 with hx | hx
  · rw [Real.toNNReal_of_nonpos hx, zero_mul]
  · rw [Real.toNNReal_of_nonpos (neg_nonpos.mpr hx), mul_zero]

/-- Pointwise absolute value $|h| \in C(X, \mathbb{R}_{\ge 0})$ for $h \in C(X, \mathbb{R})$. -/
def absToNNReal (h : C(X, ℝ)) : C(X, ℝ≥0) :=
  ⟨fun x ↦ ⟨|h x|, abs_nonneg _⟩, h.continuous.abs.nonnegMk _⟩

/-- Evaluation of `ContinuousMap.absToNNReal`. -/
@[simp, grind =]
theorem absToNNReal_apply (h : C(X, ℝ)) (x : X) : (h.absToNNReal x : ℝ) = |h x| :=
  rfl

/-- Multiplicativity of `ContinuousMap.absToNNReal`. -/
@[simp, grind =]
theorem absToNNReal_mul (h₁ h₂ : C(X, ℝ)) :
    (h₁ * h₂).absToNNReal = h₁.absToNNReal * h₂.absToNNReal := by
  ext x
  change |(h₁ * h₂) x| = |h₁ x| * |h₂ x|
  exact abs_mul (h₁ x) (h₂ x)

/-- `absToNNReal (nnrealToRealHom f) = f` for $f \in C(X, \mathbb{R}_{\ge 0})$. -/
@[simp, grind =]
theorem absToNNReal_nnrealToRealHom (f : C(X, ℝ≥0)) :
    (nnrealToRealHom f).absToNNReal = f := by
  ext x
  change |(f x : ℝ)| = (f x : ℝ)
  exact abs_of_nonneg (f x).val_nonneg

/-- Squaring `nnrealToRealHom h.absToNNReal` equals $h^2$ in $C(X, \mathbb{R})$. -/
theorem nnrealToRealHom_absToNNReal_sq (h : C(X, ℝ)) :
    nnrealToRealHom h.absToNNReal ^ 2 = h ^ 2 := by
  ext x
  simp [sq_abs]

/-- `posPartNNReal` and `(-h).posPartNNReal` sum to `absToNNReal h`. -/
theorem posPartNNReal_add_neg (h : C(X, ℝ)) :
    h.posPartNNReal + (-h).posPartNNReal = h.absToNNReal := by
  ext x
  change max (h x) 0 + max (-h x) 0 = |h x|
  rcases le_total (h x) 0 with hx | hx
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_add, abs_of_nonpos hx]
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), add_zero, abs_of_nonneg hx]

end NonnegBasic

/-! ### 2. Vechtomov's ideal correspondence and Gelfand property of $C_+(X)$ -/

section VechtomovIdeals

variable {X : Type*} [TopologicalSpace X]

private lemma exists_continuous_mul_eq_sq_of_le {f g : C(X, ℝ≥0)} (hfg : ∀ x, f x ≤ g x) :
    ∃ k : C(X, ℝ≥0), f ^ 2 = k * g := by
  let kFun : X → ℝ≥0 := fun x ↦ if g x = 0 then 0 else f x ^ 2 / g x
  have hk_real : Continuous fun x : X ↦ (kFun x : ℝ) := by
    rw [continuous_iff_continuousAt]
    intro x₀
    by_cases hg₀ : g x₀ = 0
    · rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hopen : IsOpen {x : X | (f x : ℝ) < ε} :=
        isOpen_lt (NNReal.continuous_coe.comp f.continuous) continuous_const
      have hx₀ : x₀ ∈ {x : X | (f x : ℝ) < ε} := by
        change (f x₀ : ℝ) < ε
        have hf0 : f x₀ = 0 := le_antisymm ((hfg x₀).trans hg₀.le) bot_le
        simpa [hf0] using hε
      filter_upwards [hopen.mem_nhds hx₀] with x hx
      have hle : kFun x ≤ f x := by
        dsimp only [kFun]
        split_ifs with hgx
        · exact bot_le
        · have hpos : 0 < g x := pos_iff_ne_zero.mpr hgx
          rw [div_le_iff₀ hpos, sq]
          exact mul_le_mul_of_nonneg_left (hfg x) bot_le
      have hk0 : (kFun x₀ : ℝ) = 0 := by simp [kFun, hg₀]
      rw [hk0, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
      exact (NNReal.coe_le_coe.mpr hle).trans_lt hx
    · have hopen : {x : X | g x ≠ 0} ∈ 𝓝 x₀ :=
        (isClosed_singleton.isOpen_compl.preimage g.continuous).mem_nhds hg₀
      have hcontAt : ContinuousAt (fun x ↦ ((f x ^ 2 / g x : ℝ≥0) : ℝ)) x₀ :=
        NNReal.continuous_coe.continuousAt.comp
          ((f.continuous.pow 2).continuousAt.div g.continuous.continuousAt hg₀)
      refine hcontAt.congr ?_
      filter_upwards [hopen] with x hx
      simp [kFun, hx]
  have hk_cont : Continuous kFun := continuous_induced_rng.mpr hk_real
  refine ⟨⟨kFun, hk_cont⟩, ?_⟩
  ext x
  simp only [pow_apply, mul_apply, coe_mk, kFun]
  split_ifs with hgx
  · have hf0 : f x = 0 := le_antisymm ((hfg x).trans hgx.le) bot_le
    simp [hf0, hgx]
  · change (f x : ℝ) ^ 2 = ((f x : ℝ) ^ 2 / (g x : ℝ)) * (g x : ℝ)
    exact (div_mul_cancel₀ _ (NNReal.coe_ne_zero.mpr hgx)).symm

/-- Every prime ideal $Q$ of $C(X, \mathbb{R}_{\ge 0})$ is order-convex: if $f \le g$ pointwise and
$g \in Q$, then $f \in Q$. -/
theorem mem_of_le_of_isPrime_nnreal {Q : Ideal C(X, ℝ≥0)} (hQ : Q.IsPrime) {f g : C(X, ℝ≥0)}
    (hfg : ∀ x, f x ≤ g x) (hg : g ∈ Q) : f ∈ Q := by
  obtain ⟨k, hk⟩ := exists_continuous_mul_eq_sq_of_le hfg
  have hsq : f * f ∈ Q := by
    rw [← sq, hk]
    exact Q.mul_mem_left k hg
  exact (hQ.mem_or_mem hsq).elim id id

/-- Every maximal ideal of $C(X, \mathbb{R}_{\ge 0})$ is prime. -/
theorem isPrime_of_isMaximal_nnreal {N : Ideal C(X, ℝ≥0)} (hN : N.IsMaximal) : N.IsPrime := by
  refine ⟨hN.ne_top, fun {a b} hab ↦ ?_⟩
  by_cases ha : a ∈ N
  · exact Or.inl ha
  · right
    have hlt : N < N ⊔ Ideal.span {a} := lt_of_le_of_ne le_sup_left fun h ↦
      ha (h ▸ (le_sup_right : Ideal.span {a} ≤ N ⊔ Ideal.span {a}) (Ideal.subset_span rfl))
    have htop : N ⊔ Ideal.span {a} = ⊤ :=
      by_contra fun hne ↦ hlt.ne (hN.eq_of_le hne le_sup_left)
    have h1 : (1 : C(X, ℝ≥0)) ∈ N ⊔ Ideal.span {a} := htop ▸ Submodule.mem_top
    obtain ⟨n, hn, r, hr, hnr⟩ := Submodule.mem_sup.mp h1
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hr
    have hmul : (n + r) * b = 1 * b := congrArg (· * b) hnr
    rw [one_mul, add_mul, hs, mul_comm a s, mul_assoc s a b] at hmul
    rw [← hmul]
    exact N.add_mem (N.mul_mem_right b hn) (N.mul_mem_left s hab)

/-- Extension of a prime ideal $Q$ of $C(X, \mathbb{R}_{\ge 0})$ to an ideal
$\{h \in C(X, \mathbb{R}) \mid |h| \in Q\}$ of $C(X, \mathbb{R})$. -/
def nnrealIdealExtend (Q : Ideal C(X, ℝ≥0)) (hQ : Q.IsPrime) : Ideal C(X, ℝ) where
  carrier := {h : C(X, ℝ) | h.absToNNReal ∈ Q}
  zero_mem' := by
    change (0 : C(X, ℝ)).absToNNReal ∈ Q
    have h0 : (0 : C(X, ℝ)).absToNNReal = 0 := by
      ext x; change |(0 : ℝ)| = 0; simp
    rw [h0]
    exact Q.zero_mem
  add_mem' {h₁ h₂} hh₁ hh₂ := by
    refine mem_of_le_of_isPrime_nnreal hQ (fun x ↦ ?_) (Q.add_mem hh₁ hh₂)
    change |(h₁ + h₂) x| ≤ |h₁ x| + |h₂ x|
    exact abs_add_le (h₁ x) (h₂ x)
  smul_mem' r {h} hh := by
    change (r * h).absToNNReal ∈ Q
    rw [absToNNReal_mul]
    exact Q.mul_mem_left r.absToNNReal hh

/-- Membership characterization for `ContinuousMap.nnrealIdealExtend`. -/
@[simp, grind =]
theorem mem_nnrealIdealExtend_iff {Q : Ideal C(X, ℝ≥0)} (hQ : Q.IsPrime) {h : C(X, ℝ)} :
    h ∈ nnrealIdealExtend Q hQ ↔ h.absToNNReal ∈ Q :=
  Iff.rfl

/-- `nnrealIdealExtend Q hQ` is a prime ideal of $C(X, \mathbb{R})$ contracting to $Q$. -/
theorem isPrime_nnrealIdealExtend {Q : Ideal C(X, ℝ≥0)} (hQ : Q.IsPrime) :
    (nnrealIdealExtend Q hQ).IsPrime := by
  refine ⟨fun htop ↦ hQ.ne_top ?_, fun {h₁ h₂} hmul ↦ ?_⟩
  · have h1 : (1 : C(X, ℝ)) ∈ nnrealIdealExtend Q hQ := htop ▸ Submodule.mem_top
    have h1' : (1 : C(X, ℝ≥0)) ∈ Q := by
      have heq : (1 : C(X, ℝ)).absToNNReal = 1 := by
        ext x; change |(1 : ℝ)| = 1; simp
      simpa [heq] using h1
    exact Ideal.eq_top_of_isUnit_mem Q h1' isUnit_one
  · rw [mem_nnrealIdealExtend_iff, absToNNReal_mul] at hmul
    exact hQ.mem_or_mem hmul

/-- Contraction of `nnrealIdealExtend Q hQ` along `nnrealToRealHom` recovers $Q$. -/
@[simp]
theorem comap_nnrealIdealExtend {Q : Ideal C(X, ℝ≥0)} (hQ : Q.IsPrime) :
    (nnrealIdealExtend Q hQ).comap nnrealToRealHom = Q := by
  ext f
  simp

/-- Contraction of any prime ideal of $C(X, \mathbb{R})$ is a prime ideal of
$C(X, \mathbb{R}_{\ge 0})$. -/
theorem isPrime_comap_nnrealToRealHom {P : Ideal C(X, ℝ)} (hP : P.IsPrime) :
    (P.comap nnrealToRealHom).IsPrime :=
  Ideal.IsPrime.comap nnrealToRealHom

/-- **Vechtomov's prime ideal correspondence**: every prime ideal $Q$ of $C(X, \mathbb{R}_{\ge 0})$
is the contraction of a unique prime ideal $P$ of $C(X, \mathbb{R})$. -/
theorem existsUnique_isPrime_comap_nnrealToRealHom {Q : Ideal C(X, ℝ≥0)} (hQ : Q.IsPrime) :
    ∃! P : Ideal C(X, ℝ), P.IsPrime ∧ P.comap nnrealToRealHom = Q := by
  refine ⟨nnrealIdealExtend Q hQ, ⟨isPrime_nnrealIdealExtend hQ, comap_nnrealIdealExtend hQ⟩,
    fun P ⟨hP, hPQ⟩ ↦ ?_⟩
  ext h
  have h1 : h ∈ P ↔ h ^ 2 ∈ P := ⟨fun hh ↦ by rw [sq]; exact P.mul_mem_left h hh,
    fun hh ↦ by rw [sq] at hh; exact (hP.mem_or_mem hh).elim id id⟩
  have h2 : h.absToNNReal ∈ Q ↔ nnrealToRealHom h.absToNNReal ^ 2 ∈ P := by
    rw [← hPQ, Ideal.mem_comap]
    refine ⟨fun ha ↦ by rw [sq]; exact P.mul_mem_left _ ha, fun ha ↦ ?_⟩
    rw [sq] at ha
    exact (hP.mem_or_mem ha).elim id id
  rw [mem_nnrealIdealExtend_iff, h1, h2, nnrealToRealHom_absToNNReal_sq]

/-- **Vechtomov's maximal ideal correspondence (forward)**: the contraction of any maximal ideal
of $C(X, \mathbb{R})$ is a maximal ideal of $C(X, \mathbb{R}_{\ge 0})$. -/
theorem isMaximal_comap_nnrealToRealHom {M : Ideal C(X, ℝ)} (hM : M.IsMaximal) :
    (M.comap nnrealToRealHom).IsMaximal := by
  refine ⟨⟨fun htop ↦ hM.ne_top ?_, fun I hI ↦ ?_⟩⟩
  · have h1 : (1 : C(X, ℝ≥0)) ∈ M.comap nnrealToRealHom := htop ▸ Submodule.mem_top
    exact Ideal.eq_top_of_isUnit_mem M h1 isUnit_one
  · obtain ⟨f, hfI, hfM⟩ := exists_mem_notMem_of_lt hI
    have hfM' : nnrealToRealHom f ∉ M := hfM
    have hlt : M < M ⊔ Ideal.span {nnrealToRealHom f} :=
      lt_of_le_of_ne le_sup_left fun h ↦
        hfM' (h ▸ (le_sup_right : Ideal.span {nnrealToRealHom f} ≤ _) (Ideal.subset_span rfl))
    have htop : M ⊔ Ideal.span {nnrealToRealHom f} = ⊤ :=
      by_contra fun hne ↦ hlt.ne (hM.eq_of_le hne le_sup_left)
    have h1 : (1 : C(X, ℝ)) ∈ M ⊔ Ideal.span {nnrealToRealHom f} := htop ▸ Submodule.mem_top
    obtain ⟨m, hm, s, hs, hms⟩ := Submodule.mem_sup.mp h1
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hs
    have hm_pos : m.posPartNNReal ∈ M.comap nnrealToRealHom := by
      have hm2 : m ^ 2 ∈ M := by rw [sq]; exact M.mul_mem_left m hm
      rw [← nnrealToRealHom_absToNNReal_sq] at hm2
      have habs : m.absToNNReal ∈ M.comap nnrealToRealHom := by
        rw [Ideal.mem_comap]
        exact (hM.isPrime.mem_or_mem (by simpa [sq] using hm2)).elim id id
      refine mem_of_le_of_isPrime_nnreal (isPrime_comap_nnrealToRealHom hM.isPrime) (fun x ↦ ?_)
        habs
      change max (m x) 0 ≤ |m x|
      exact max_le (le_abs_self _) (abs_nonneg _)
    let u : C(X, ℝ≥0) := 1 + (-m).posPartNNReal + (-r).posPartNNReal * f
    have hu_unit : IsUnit u := (isUnit_nnreal_iff_forall_ne_zero u).mpr fun x ↦ by
      have hpos : (1 : ℝ) ≤ (u x : ℝ) := by
        change 1 ≤ 1 + (max (-m x) 0 : ℝ) + (max (-r x) 0 : ℝ) * (f x : ℝ)
        have h1 : 0 ≤ (max (-m x) 0 : ℝ) := le_max_right _ _
        have h2 : 0 ≤ (max (-r x) 0 : ℝ) * (f x : ℝ) :=
          mul_nonneg (le_max_right _ _) (f x).val_nonneg
        linarith
      exact ne_of_gt (NNReal.coe_pos.mp (by linarith))
    have hu_eq : u = m.posPartNNReal + r.posPartNNReal * f := by
      apply nnrealToRealHom_injective
      have hm_eq := posPartNNReal_sub_neg m
      have hr_eq := posPartNNReal_sub_neg r
      have h1' : nnrealToRealHom (1 : C(X, ℝ≥0)) = (1 : C(X, ℝ)) := map_one _
      have hmul' : nnrealToRealHom (r.posPartNNReal * f) -
          nnrealToRealHom ((-r).posPartNNReal * f) = r * nnrealToRealHom f := by
        rw [map_mul, map_mul, ← sub_mul, hr_eq]
      simp only [u, map_add, h1']
      rw [← hms, hr]
      linear_combination -hm_eq - hmul'
    have huI : u ∈ I := by
      rw [hu_eq]
      exact I.add_mem (hI.le hm_pos) (I.mul_mem_left r.posPartNNReal hfI)
    exact Ideal.eq_top_of_isUnit_mem I huI hu_unit

/-- **Vechtomov's maximal ideal correspondence (inverse)**: every maximal ideal $N$ of
$C(X, \mathbb{R}_{\ge 0})$ is the contraction of a unique maximal ideal $M$ of
$C(X, \mathbb{R})$. -/
theorem existsUnique_isMaximal_comap_nnrealToRealHom {N : Ideal C(X, ℝ≥0)} (hN : N.IsMaximal) :
    ∃! M : Ideal C(X, ℝ), M.IsMaximal ∧ M.comap nnrealToRealHom = N := by
  have hNp : N.IsPrime := isPrime_of_isMaximal_nnreal hN
  obtain ⟨M, hM, hM_le⟩ := Ideal.exists_le_maximal (nnrealIdealExtend N hNp)
    (isPrime_nnrealIdealExtend hNp).ne_top
  have hMN : N ≤ M.comap nnrealToRealHom := by
    rw [← comap_nnrealIdealExtend hNp]
    exact Ideal.comap_mono hM_le
  have heq : M.comap nnrealToRealHom = N :=
    (hN.eq_of_le (isMaximal_comap_nnrealToRealHom hM).ne_top hMN).symm
  refine ⟨M, ⟨hM, heq⟩, fun M' ⟨hM', hM'N⟩ ↦ ?_⟩
  exact (existsUnique_isPrime_comap_nnrealToRealHom hNp).unique
    ⟨hM'.isPrime, hM'N⟩ ⟨hM.isPrime, heq⟩

private lemma existsUnique_maximal_of_isPrime_real {P : Ideal C(X, ℝ)} (hP : P.IsPrime) :
    ∃! M : Ideal C(X, ℝ), M.IsMaximal ∧ P ≤ M := by
  obtain ⟨M, hM, hPM⟩ := Ideal.exists_le_maximal P hP.ne_top
  refine ⟨M, ⟨hM, hPM⟩, fun M' ⟨hM', hPM'⟩ ↦ ?_⟩
  by_contra hne
  have hlt : M < M ⊔ M' := lt_of_le_of_ne le_sup_left fun h ↦
    hne (hM'.eq_of_le hM.ne_top (h ▸ le_sup_right))
  have htop : M ⊔ M' = ⊤ := by_contra fun h ↦ hlt.ne (hM.eq_of_le h le_sup_left)
  obtain ⟨f, hf, g, hg, hfg⟩ :=
    Submodule.mem_sup.mp (htop ▸ (Submodule.mem_top : (1 : C(X, ℝ)) ∈ _))
  let u₁ : C(X, ℝ) :=
    ⟨fun x ↦ max (f x - 1 / 2) 0, (f.continuous.sub continuous_const).max continuous_const⟩
  let u₂ : C(X, ℝ) :=
    ⟨fun x ↦ max (1 / 2 - f x) 0, (continuous_const.sub f.continuous).max continuous_const⟩
  have hprod : u₁ * u₂ = 0 := by
    ext x
    change max (f x - 1 / 2) 0 * max (1 / 2 - f x) 0 = 0
    rcases le_total (f x) (1 / 2) with hx | hx
    · rw [max_eq_right (a := f x - 1 / 2) (by linarith), zero_mul]
    · rw [max_eq_right (a := 1 / 2 - f x) (by linarith), mul_zero]
  rcases hP.mem_or_mem (hprod ▸ P.zero_mem) with hu₁ | hu₂
  · have hunit : IsUnit (u₁ + g ^ 2) := (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr fun x ↦ by
      have hfgx : f x + g x = 1 := congrArg (fun k : C(X, ℝ) ↦ k x) hfg
      have hpos : 0 < max (f x - 1 / 2) 0 + g x ^ 2 := by
        rcases lt_or_ge (1 / 2) (f x) with hx | hx
        · have : 0 < max (f x - 1 / 2) 0 := lt_max_of_lt_left (by linarith)
          nlinarith [sq_nonneg (g x)]
        · have : 0 ≤ max (f x - 1 / 2) 0 := le_max_right _ _
          nlinarith [sq_nonneg (g x)]
      exact ne_of_gt hpos
    exact hM'.ne_top (Ideal.eq_top_of_isUnit_mem M'
      (M'.add_mem (hPM' hu₁) (by rw [sq]; exact M'.mul_mem_left g hg)) hunit)
  · have hunit : IsUnit (u₂ + f ^ 2) := (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr fun x ↦ by
      have hpos : 0 < max (1 / 2 - f x) 0 + f x ^ 2 := by
        rcases lt_or_ge (f x) (1 / 2) with hx | hx
        · have : 0 < max (1 / 2 - f x) 0 := lt_max_of_lt_left (by linarith)
          nlinarith [sq_nonneg (f x)]
        · have : 0 ≤ max (1 / 2 - f x) 0 := le_max_right _ _
          nlinarith [sq_nonneg (f x)]
      exact ne_of_gt hpos
    exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M
      (M.add_mem (hPM hu₂) (by rw [sq]; exact M.mul_mem_left f hf)) hunit)

/-- **Gelfand property of $C_+(X)$**: every prime ideal of $C(X, \mathbb{R}_{\ge 0})$ is contained
in a unique maximal ideal of $C(X, \mathbb{R}_{\ge 0})$. -/
theorem existsUnique_isMaximal_ge_of_isPrime_nnreal {Q : Ideal C(X, ℝ≥0)} (hQ : Q.IsPrime) :
    ∃! N : Ideal C(X, ℝ≥0), N.IsMaximal ∧ Q ≤ N := by
  have hQp : (nnrealIdealExtend Q hQ).IsPrime := isPrime_nnrealIdealExtend hQ
  obtain ⟨M, ⟨hM, hQM⟩, hM_uniq⟩ := existsUnique_maximal_of_isPrime_real hQp
  refine ⟨M.comap nnrealToRealHom, ⟨isMaximal_comap_nnrealToRealHom hM, ?_⟩,
    fun N ⟨hN, hQN⟩ ↦ ?_⟩
  · rw [← comap_nnrealIdealExtend hQ]
    exact Ideal.comap_mono hQM
  · obtain ⟨M', ⟨hM', hM'N⟩, _⟩ := existsUnique_isMaximal_comap_nnrealToRealHom hN
    have hQM' : nnrealIdealExtend Q hQ ≤ M' := by
      intro h hh
      have h1 : h ^ 2 ∈ M' := by
        rw [← nnrealToRealHom_absToNNReal_sq]
        have hmem : h.absToNNReal ∈ M'.comap nnrealToRealHom := hM'N ▸ hQN hh
        rw [Ideal.mem_comap] at hmem
        rw [sq]
        exact M'.mul_mem_left _ hmem
      rw [sq] at h1
      exact (hM'.isPrime.mem_or_mem h1).elim id id
    have hMeq : M' = M := hM_uniq M' ⟨hM', hQM'⟩
    rw [← hM'N, hMeq]

end VechtomovIdeals

/-! ### 3. Stone--Čech characterization of maximal ideals -/

section StoneCechMaximalIdeals

variable {X : Type*} [TopologicalSpace X]

/-- For $p \in \beta X$, the ideal $M^p := \{f \in C(X, \mathbb{R}) \mid p \in
\overline{\eta_X(Z(f))}^{\beta X}\}$. -/
def stoneCechMaximalIdeal (p : StoneCech X) : Ideal C(X, ℝ) where
  carrier := {f : C(X, ℝ) | p ∈ closure (stoneCechUnit '' f.zeroSet)}
  zero_mem' := by
    have hz : (0 : C(X, ℝ)).zeroSet = Set.univ := by ext x; simp
    change p ∈ closure (stoneCechUnit '' (0 : C(X, ℝ)).zeroSet)
    rw [hz, Set.image_univ, denseRange_stoneCechUnit.closure_range]
    exact Set.mem_univ p
  add_mem' {f g} hf hg := by
    have hinter : f.zeroSet ∩ g.zeroSet ⊆ (f + g).zeroSet := fun x ⟨hfx, hgx⟩ ↦ by
      simp only [mem_zeroSet_iff, add_apply] at hfx hgx ⊢
      rw [hfx, hgx, add_zero]
    have hcl := TopologicalSpace.closure_stoneCechUnit_inter_of_mem_zeroSets
      (TopologicalSpace.mem_zeroSets_iff.mpr ⟨f, rfl⟩)
      (TopologicalSpace.mem_zeroSets_iff.mpr ⟨g, rfl⟩)
    have hmem : p ∈ closure (stoneCechUnit '' (f.zeroSet ∩ g.zeroSet)) := hcl ▸ ⟨hf, hg⟩
    exact closure_mono (Set.image_mono hinter) hmem
  smul_mem' r {f} hf := by
    have hsub : f.zeroSet ⊆ (r * f).zeroSet := fun x hx ↦ by
      simp only [mem_zeroSet_iff, mul_apply] at hx ⊢
      rw [hx, mul_zero]
    exact closure_mono (Set.image_mono hsub) hf

/-- Membership characterization for `ContinuousMap.stoneCechMaximalIdeal`. -/
@[simp, grind =]
theorem mem_stoneCechMaximalIdeal_iff {p : StoneCech X} {f : C(X, ℝ)} :
    f ∈ stoneCechMaximalIdeal p ↔ p ∈ closure (stoneCechUnit '' f.zeroSet) :=
  Iff.rfl

private lemma stoneCechMaximalIdeal_ne_top (p : StoneCech X) :
    stoneCechMaximalIdeal p ≠ ⊤ := by
  intro htop
  have h1 : (1 : C(X, ℝ)) ∈ stoneCechMaximalIdeal p := htop ▸ Submodule.mem_top
  have hz : (1 : C(X, ℝ)).zeroSet = ∅ := by ext x; simp
  rw [mem_stoneCechMaximalIdeal_iff, hz, Set.image_empty, closure_empty] at h1
  exact h1

private lemma exists_le_stoneCechMaximalIdeal {I : Ideal C(X, ℝ)} (hI : I ≠ ⊤) :
    ∃ p : StoneCech X, I ≤ stoneCechMaximalIdeal p := by
  let F : I → Set (StoneCech X) := fun f ↦ closure (stoneCechUnit '' f.val.zeroSet)
  have : Nonempty I := ⟨⟨0, I.zero_mem⟩⟩
  have hdir : Directed (· ⊇ ·) F := fun f g ↦ by
    refine ⟨⟨f.val ^ 2 + g.val ^ 2,
      I.add_mem (by rw [sq]; exact I.mul_mem_left _ f.property)
        (by rw [sq]; exact I.mul_mem_left _ g.property)⟩, ?_, ?_⟩
    · refine closure_mono (Set.image_mono fun x hx ↦ ?_)
      have h0 : f.val x ^ 2 + g.val x ^ 2 = 0 := hx
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (f.val x), sq_nonneg (g.val x)])
    · refine closure_mono (Set.image_mono fun x hx ↦ ?_)
      have h0 : f.val x ^ 2 + g.val x ^ 2 = 0 := hx
      exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (f.val x), sq_nonneg (g.val x)])
  have hne : ∀ f : I, (F f).Nonempty := fun f ↦ by
    have hnu : ¬ IsUnit f.val := fun hu ↦ hI (Ideal.eq_top_of_isUnit_mem I f.property hu)
    have hzn : f.val.zeroSet.Nonempty :=
      Set.ne_empty_iff_nonempty.mp (mt (isUnit_iff_zeroSet_eq_empty f.val).mpr hnu)
    obtain ⟨x, hx⟩ := hzn
    exact ⟨stoneCechUnit x, subset_closure ⟨x, hx, rfl⟩⟩
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F hdir hne
    (fun _ ↦ isClosed_closure.isCompact) (fun _ ↦ isClosed_closure)
  exact ⟨p, fun f hf ↦ Set.mem_iInter.mp hp ⟨f, hf⟩⟩

private lemma eq_of_stoneCechMaximalIdeal_le {p q : StoneCech X}
    (h : stoneCechMaximalIdeal p ≤ stoneCechMaximalIdeal q) : p = q := by
  have : NormalSpace (StoneCech X) := NormalSpace.of_compactSpace_r1Space
  by_contra hne
  obtain ⟨φ, hφc, hφp, hφq⟩ :=
    CompletelyRegularSpace.completely_regular p {q} isClosed_singleton
      (fun hmem ↦ hne (Set.mem_singleton_iff.mp hmem))
  let ψ : C(StoneCech X, ℝ) := ⟨fun z ↦ max 0 ((φ z : ℝ) - 1 / 2),
    continuous_const.max ((continuous_subtypeVal.comp hφc).sub continuous_const)⟩
  let ψX : C(X, ℝ) := ψ.comp ⟨stoneCechUnit, continuous_stoneCechUnit⟩
  have hψ_p : ψX ∈ stoneCechMaximalIdeal p := by
    rw [mem_stoneCechMaximalIdeal_iff]
    let U : Set (StoneCech X) := {z | (φ z : ℝ) < 1 / 2}
    have hUo : IsOpen U := isOpen_lt (continuous_subtypeVal.comp hφc) continuous_const
    have hpU : p ∈ U := by change (φ p : ℝ) < 1 / 2; rw [hφp]; norm_num
    have hz_cl : p ∈ closure (U ∩ Set.range stoneCechUnit) :=
      denseRange_stoneCechUnit.open_subset_closure_inter hUo hpU
    refine closure_mono ?_ hz_cl
    rintro _ ⟨hzU, ⟨x, rfl⟩⟩
    refine ⟨x, ?_, rfl⟩
    change max 0 ((φ (stoneCechUnit x) : ℝ) - 1 / 2) = 0
    exact max_eq_left (by linarith [show (φ (stoneCechUnit x) : ℝ) < 1 / 2 from hzU])
  have h1_mem : (φ q : ℝ) = 1 := congrArg Subtype.val (hφq (Set.mem_singleton q))
  have h_open : q ∈ {z : StoneCech X | (3 / 4 : ℝ) < (φ z : ℝ)} := by
    change (3 / 4 : ℝ) < (φ q : ℝ); rw [h1_mem]; norm_num
  have h_isOpen : IsOpen {z : StoneCech X | (3 / 4 : ℝ) < (φ z : ℝ)} :=
    isOpen_lt continuous_const (continuous_subtypeVal.comp hφc)
  have hnot : q ∉ closure (stoneCechUnit '' ψX.zeroSet) := by
    rw [mem_closure_iff]
    push Not
    refine ⟨{z : StoneCech X | (3 / 4 : ℝ) < (φ z : ℝ)}, h_isOpen, h_open, ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]
    rintro _ ⟨hz_gt, ⟨x, hx0, rfl⟩⟩
    have hψ0 : max 0 ((φ (stoneCechUnit x) : ℝ) - 1 / 2) = 0 := hx0
    have hle : (φ (stoneCechUnit x) : ℝ) ≤ 1 / 2 := by
      linarith [le_max_right (0 : ℝ) ((φ (stoneCechUnit x) : ℝ) - 1 / 2)]
    linarith [show (3 / 4 : ℝ) < (φ (stoneCechUnit x) : ℝ) from hz_gt]
  exact hnot (mem_stoneCechMaximalIdeal_iff.mp (h hψ_p))

/-- Every ideal `stoneCechMaximalIdeal p` ($p \in \beta X$) is a maximal ideal of
$C(X, \mathbb{R})$. -/
theorem isMaximal_stoneCechMaximalIdeal (p : StoneCech X) :
    (stoneCechMaximalIdeal p).IsMaximal := by
  refine ⟨⟨stoneCechMaximalIdeal_ne_top p, fun I hI ↦ ?_⟩⟩
  by_contra hne
  obtain ⟨q, hIq⟩ := exists_le_stoneCechMaximalIdeal hne
  have hpq : p = q := eq_of_stoneCechMaximalIdeal_le (hI.le.trans hIq)
  exact hI.not_ge (hpq ▸ hIq)

/-- For any topological space $X$, every maximal ideal of $C(X, \mathbb{R})$ equals
`stoneCechMaximalIdeal p` for a unique $p \in \beta X$. -/
theorem existsUnique_eq_stoneCechMaximalIdeal {M : Ideal C(X, ℝ)}
    (hM : M.IsMaximal) : ∃! p : StoneCech X, M = stoneCechMaximalIdeal p := by
  obtain ⟨p, hMp⟩ := exists_le_stoneCechMaximalIdeal hM.ne_top
  have hEq : M = stoneCechMaximalIdeal p := hM.eq_of_le (stoneCechMaximalIdeal_ne_top p) hMp
  refine ⟨p, hEq, fun q hMq ↦ ?_⟩
  exact (eq_of_stoneCechMaximalIdeal_le (hEq ▸ hMq.le)).symm

/-- For $p \in \beta X$, the maximal ideal $M_+^p := \{f \in C_+(X) \mid p \in
\overline{\eta_X(Z_+(f))}^{\beta X}\}$ of $C(X, \mathbb{R}_{\ge 0})$. -/
def stoneCechNonnegMaximalIdeal (p : StoneCech X) : Ideal C(X, ℝ≥0) :=
  (stoneCechMaximalIdeal p).comap nnrealToRealHom

/-- Membership characterization for `ContinuousMap.stoneCechNonnegMaximalIdeal`. -/
@[simp, grind =]
theorem mem_stoneCechNonnegMaximalIdeal_iff {p : StoneCech X} {f : C(X, ℝ≥0)} :
    f ∈ stoneCechNonnegMaximalIdeal p ↔ p ∈ closure (stoneCechUnit '' f.nnrealZeroSet) := by
  simp [stoneCechNonnegMaximalIdeal]

/-- Every ideal `stoneCechNonnegMaximalIdeal p` ($p \in \beta X$) is a maximal ideal of
$C(X, \mathbb{R}_{\ge 0})$. -/
theorem isMaximal_stoneCechNonnegMaximalIdeal (p : StoneCech X) :
    (stoneCechNonnegMaximalIdeal p).IsMaximal :=
  isMaximal_comap_nnrealToRealHom (isMaximal_stoneCechMaximalIdeal p)

/-- For any topological space $X$, every maximal ideal of $C(X, \mathbb{R}_{\ge 0})$ equals
`stoneCechNonnegMaximalIdeal p` for a unique $p \in \beta X$. -/
theorem existsUnique_eq_stoneCechNonnegMaximalIdeal {N : Ideal C(X, ℝ≥0)}
    (hN : N.IsMaximal) : ∃! p : StoneCech X, N = stoneCechNonnegMaximalIdeal p := by
  obtain ⟨M, ⟨hM, hMN⟩, _⟩ := existsUnique_isMaximal_comap_nnrealToRealHom hN
  obtain ⟨p, hMp, hp_uniq⟩ := existsUnique_eq_stoneCechMaximalIdeal hM
  refine ⟨p, ?_, fun q hNq ↦ hp_uniq q ?_⟩
  · rw [← hMN, hMp]; rfl
  · have := (existsUnique_isMaximal_comap_nnrealToRealHom hN).unique
      ⟨isMaximal_stoneCechMaximalIdeal q, hNq.symm⟩ ⟨hM, hMN⟩
    exact this.symm

end StoneCechMaximalIdeals

/-! ### 4. Hewitt's and Ray's isomorphism theorems for realcompact spaces -/

section RealcompactIsomorphism

/-- Restriction of a ring isomorphism $C(X, \mathbb{R}) \simeq+* C(Y, \mathbb{R})$ to a semiring
isomorphism $C(X, \mathbb{R}_{\ge 0}) \simeq+* C(Y, \mathbb{R}_{\ge 0})$. -/
noncomputable def ringEquivToNNReal {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : C(X, ℝ) ≃+* C(Y, ℝ)) : C(X, ℝ≥0) ≃+* C(Y, ℝ≥0) :=
  let toFn (f : C(X, ℝ≥0)) : C(Y, ℝ≥0) :=
    ⟨fun y ↦ ⟨e (nnrealToRealHom f) y, by
      let s : C(X, ℝ) :=
        ⟨fun x ↦ Real.sqrt (f x), (NNReal.continuous_coe.comp f.continuous).sqrt⟩
      have hsq : s ^ 2 = nnrealToRealHom f := by ext x; simp [s]
      rw [← hsq, map_pow, pow_apply]
      exact sq_nonneg _⟩, (e (nnrealToRealHom f)).continuous.nonnegMk _⟩
  let invFn (g : C(Y, ℝ≥0)) : C(X, ℝ≥0) :=
    ⟨fun x ↦ ⟨e.symm (nnrealToRealHom g) x, by
      let s : C(Y, ℝ) :=
        ⟨fun y ↦ Real.sqrt (g y), (NNReal.continuous_coe.comp g.continuous).sqrt⟩
      have hsq : s ^ 2 = nnrealToRealHom g := by ext y; simp [s]
      rw [← hsq, map_pow, pow_apply]
      exact sq_nonneg _⟩, (e.symm (nnrealToRealHom g)).continuous.nonnegMk _⟩
  { toFun := toFn
    invFun := invFn
    left_inv := fun f ↦ ContinuousMap.ext fun x ↦ NNReal.coe_injective <| by
      have heq : nnrealToRealHom (toFn f) = e (nnrealToRealHom f) := by ext y; rfl
      change e.symm (nnrealToRealHom (toFn f)) x = (f x : ℝ)
      rw [heq, e.symm_apply_apply]
      rfl
    right_inv := fun g ↦ ContinuousMap.ext fun y ↦ NNReal.coe_injective <| by
      have heq : nnrealToRealHom (invFn g) = e.symm (nnrealToRealHom g) := by ext x; rfl
      change e (nnrealToRealHom (invFn g)) y = (g y : ℝ)
      rw [heq, e.apply_symm_apply]
      rfl
    map_mul' := fun f₁ f₂ ↦ ContinuousMap.ext fun y ↦ NNReal.coe_injective <| by
      change e (nnrealToRealHom (f₁ * f₂)) y =
        e (nnrealToRealHom f₁) y * e (nnrealToRealHom f₂) y
      simp [map_mul]
    map_add' := fun f₁ f₂ ↦ ContinuousMap.ext fun y ↦ NNReal.coe_injective <| by
      change e (nnrealToRealHom (f₁ + f₂)) y =
        e (nnrealToRealHom f₁) y + e (nnrealToRealHom f₂) y
      simp [map_add] }

/-- Evaluation of `ContinuousMap.ringEquivToNNReal`. -/
@[simp, grind =]
theorem ringEquivToNNReal_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : C(X, ℝ) ≃+* C(Y, ℝ)) (f : C(X, ℝ≥0)) (y : Y) :
    (ringEquivToNNReal e f y : ℝ) = e (nnrealToRealHom f) y :=
  rfl

private lemma nnrealEquiv_sub_eq_of_eq_sub {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (ψ : C(X, ℝ≥0) ≃+* C(Y, ℝ≥0)) {h : C(X, ℝ)} {a b : C(X, ℝ≥0)}
    (hab : h = nnrealToRealHom a - nnrealToRealHom b) :
    nnrealToRealHom (ψ h.posPartNNReal) - nnrealToRealHom (ψ (-h).posPartNNReal) =
      nnrealToRealHom (ψ a) - nnrealToRealHom (ψ b) := by
  have heq : h.posPartNNReal + b = (-h).posPartNNReal + a := by
    apply nnrealToRealHom_injective
    have hsub := posPartNNReal_sub_neg h
    rw [map_add, map_add]
    have h1 : nnrealToRealHom h.posPartNNReal + nnrealToRealHom b =
        nnrealToRealHom (-h).posPartNNReal + nnrealToRealHom a := by
      calc nnrealToRealHom h.posPartNNReal + nnrealToRealHom b
          = (h + nnrealToRealHom (-h).posPartNNReal) + nnrealToRealHom b := by
            linear_combination hsub
        _ = (nnrealToRealHom a - nnrealToRealHom b + nnrealToRealHom (-h).posPartNNReal) +
            nnrealToRealHom b := by rw [hab]
        _ = nnrealToRealHom (-h).posPartNNReal + nnrealToRealHom a := by ring
    exact h1
  have hψ := congrArg ψ heq
  rw [map_add, map_add] at hψ
  have hψ' := congrArg nnrealToRealHom hψ
  rw [map_add, map_add] at hψ'
  exact sub_eq_sub_iff_add_eq_add.mpr
    (by rw [add_comm (nnrealToRealHom (ψ a)), ← hψ', add_comm])

/-- Extension of a semiring isomorphism $C(X, \mathbb{R}_{\ge 0}) \simeq+* C(Y, \mathbb{R}_{\ge 0})$
to a ring isomorphism $C(X, \mathbb{R}) \simeq+* C(Y, \mathbb{R})$. -/
def nnrealEquivToRing {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (ψ : C(X, ℝ≥0) ≃+* C(Y, ℝ≥0)) : C(X, ℝ) ≃+* C(Y, ℝ) where
  toFun h := nnrealToRealHom (ψ h.posPartNNReal) - nnrealToRealHom (ψ (-h).posPartNNReal)
  invFun k := nnrealToRealHom (ψ.symm k.posPartNNReal) -
    nnrealToRealHom (ψ.symm (-k).posPartNNReal)
  left_inv h := by
    have hsub := nnrealEquiv_sub_eq_of_eq_sub ψ.symm (h := nnrealToRealHom (ψ h.posPartNNReal) -
      nnrealToRealHom (ψ (-h).posPartNNReal)) rfl
    change nnrealToRealHom (ψ.symm (nnrealToRealHom (ψ h.posPartNNReal) -
        nnrealToRealHom (ψ (-h).posPartNNReal)).posPartNNReal) -
      nnrealToRealHom (ψ.symm (-(nnrealToRealHom (ψ h.posPartNNReal) -
        nnrealToRealHom (ψ (-h).posPartNNReal))).posPartNNReal) = h
    rw [hsub, ψ.symm_apply_apply, ψ.symm_apply_apply]
    exact posPartNNReal_sub_neg h
  right_inv k := by
    have hsub := nnrealEquiv_sub_eq_of_eq_sub ψ (h := nnrealToRealHom (ψ.symm k.posPartNNReal) -
      nnrealToRealHom (ψ.symm (-k).posPartNNReal)) rfl
    change nnrealToRealHom (ψ (nnrealToRealHom (ψ.symm k.posPartNNReal) -
        nnrealToRealHom (ψ.symm (-k).posPartNNReal)).posPartNNReal) -
      nnrealToRealHom (ψ (-(nnrealToRealHom (ψ.symm k.posPartNNReal) -
        nnrealToRealHom (ψ.symm (-k).posPartNNReal))).posPartNNReal) = k
    rw [hsub, ψ.apply_symm_apply, ψ.apply_symm_apply]
    exact posPartNNReal_sub_neg k
  map_mul' h₁ h₂ := by
    have hmul : h₁ * h₂ =
        nnrealToRealHom (h₁.posPartNNReal * h₂.posPartNNReal +
          (-h₁).posPartNNReal * (-h₂).posPartNNReal) -
        nnrealToRealHom (h₁.posPartNNReal * (-h₂).posPartNNReal +
          (-h₁).posPartNNReal * h₂.posPartNNReal) := by
      have d₁ := posPartNNReal_sub_neg h₁
      have d₂ := posPartNNReal_sub_neg h₂
      simp only [map_add, map_mul]
      calc h₁ * h₂
          = (nnrealToRealHom h₁.posPartNNReal - nnrealToRealHom (-h₁).posPartNNReal) *
            (nnrealToRealHom h₂.posPartNNReal - nnrealToRealHom (-h₂).posPartNNReal) := by
            rw [d₁, d₂]
        _ = (nnrealToRealHom h₁.posPartNNReal * nnrealToRealHom h₂.posPartNNReal +
              nnrealToRealHom (-h₁).posPartNNReal * nnrealToRealHom (-h₂).posPartNNReal) -
            (nnrealToRealHom h₁.posPartNNReal * nnrealToRealHom (-h₂).posPartNNReal +
              nnrealToRealHom (-h₁).posPartNNReal * nnrealToRealHom h₂.posPartNNReal) := by ring
    change nnrealToRealHom (ψ (h₁ * h₂).posPartNNReal) -
        nnrealToRealHom (ψ (-(h₁ * h₂)).posPartNNReal) =
      (nnrealToRealHom (ψ h₁.posPartNNReal) - nnrealToRealHom (ψ (-h₁).posPartNNReal)) *
        (nnrealToRealHom (ψ h₂.posPartNNReal) - nnrealToRealHom (ψ (-h₂).posPartNNReal))
    rw [nnrealEquiv_sub_eq_of_eq_sub ψ hmul]
    simp only [map_add, map_mul]
    ring
  map_add' h₁ h₂ := by
    have hadd : h₁ + h₂ =
        nnrealToRealHom (h₁.posPartNNReal + h₂.posPartNNReal) -
        nnrealToRealHom ((-h₁).posPartNNReal + (-h₂).posPartNNReal) := by
      have d₁ := posPartNNReal_sub_neg h₁
      have d₂ := posPartNNReal_sub_neg h₂
      simp only [map_add]
      calc h₁ + h₂
          = (nnrealToRealHom h₁.posPartNNReal - nnrealToRealHom (-h₁).posPartNNReal) +
            (nnrealToRealHom h₂.posPartNNReal - nnrealToRealHom (-h₂).posPartNNReal) := by
            rw [d₁, d₂]
        _ = (nnrealToRealHom h₁.posPartNNReal + nnrealToRealHom h₂.posPartNNReal) -
            (nnrealToRealHom (-h₁).posPartNNReal + nnrealToRealHom (-h₂).posPartNNReal) := by ring
    change nnrealToRealHom (ψ (h₁ + h₂).posPartNNReal) -
        nnrealToRealHom (ψ (-(h₁ + h₂)).posPartNNReal) =
      (nnrealToRealHom (ψ h₁.posPartNNReal) - nnrealToRealHom (ψ (-h₁).posPartNNReal)) +
        (nnrealToRealHom (ψ h₂.posPartNNReal) - nnrealToRealHom (ψ (-h₂).posPartNNReal))
    rw [nnrealEquiv_sub_eq_of_eq_sub ψ hadd]
    simp only [map_add]
    ring

/-- Evaluation of `ContinuousMap.nnrealEquivToRing` on nonnegative functions
`nnrealToRealHom f`. -/
@[simp, grind =]
theorem nnrealEquivToRing_nnrealToRealHom {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (ψ : C(X, ℝ≥0) ≃+* C(Y, ℝ≥0)) (f : C(X, ℝ≥0)) :
    nnrealEquivToRing ψ (nnrealToRealHom f) = nnrealToRealHom (ψ f) := by
  change nnrealToRealHom (ψ (nnrealToRealHom f).posPartNNReal) -
      nnrealToRealHom (ψ (-nnrealToRealHom f).posPartNNReal) = nnrealToRealHom (ψ f)
  have h1 : (nnrealToRealHom f).posPartNNReal = f := by
    ext x; simp
  have h2 : (-nnrealToRealHom f).posPartNNReal = 0 := by
    ext x
    change (Real.toNNReal (-(f x : ℝ)) : ℝ) = 0
    simp
  rw [h1, h2, map_zero, map_zero, sub_zero]

/-- For arbitrary topological spaces $X$ and $Y$, $C(X, \mathbb{R}) \simeq+* C(Y, \mathbb{R})$
iff $C(X, \mathbb{R}_{\ge 0}) \simeq+* C(Y, \mathbb{R}_{\ge 0})$. -/
theorem nonempty_realRingEquiv_iff_nonempty_nnrealRingEquiv {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] :
    Nonempty (C(X, ℝ) ≃+* C(Y, ℝ)) ↔ Nonempty (C(X, ℝ≥0) ≃+* C(Y, ℝ≥0)) :=
  ⟨fun ⟨e⟩ ↦ ⟨ringEquivToNNReal e⟩, fun ⟨ψ⟩ ↦ ⟨nnrealEquivToRing ψ⟩⟩

/-- On a realcompact space $X$, every ring homomorphism $\chi : C(X, \mathbb{R}) \to+* \mathbb{R}$
is evaluation at a unique point $x \in X$. -/
theorem existsUnique_point_of_ringHom_of_isRealcompact {X : Type u} [TopologicalSpace X]
    (hX : TopologicalSpace.IsRealcompactSpace X) (χ : C(X, ℝ) →+* ℝ) :
    ∃! x : X, ∀ f : C(X, ℝ), χ f = f x := by
  have : T35Space X := hX.t35Space
  let eTop : C(X, ℝ) ≃+* (⊤ : Subring C(X, ℝ)) := (Subring.topEquiv (R := C(X, ℝ))).symm
  let χ' : (⊤ : Subring C(X, ℝ)) →+* ℝ := χ.comp eTop.symm.toRingHom
  obtain ⟨p, hp, hp_uniq⟩ :=
    IsIntermediateRing.existsUnique_upsilonA_of_ringHom (A := (⊤ : Subring C(X, ℝ))) χ'
  have hupsilon : TopologicalSpace.hewittRealcompactification X = Set.range stoneCechUnit :=
    (TopologicalSpace.isRealcompactSpace_iff_hewittRealcompactification_eq_range X).mp hX
  have hp_range : p.val ∈ Set.range (stoneCechUnit (α := X)) := by
    rw [← hupsilon, TopologicalSpace.mem_hewittRealcompactification_iff]
    intro C hC hsub
    obtain ⟨g, hgC⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hC
    rw [hgC]
    have hg_ne : ∀ x : X, g (stoneCechUnit x) ≠ 0 := fun x ↦ by
      have hx : stoneCechUnit x ∈ C := hsub ⟨x, rfl⟩
      rw [hgC] at hx
      exact hx
    let gX : C(X, ℝ) := g.comp ⟨stoneCechUnit, continuous_stoneCechUnit⟩
    let invGX : C(X, ℝ) :=
      ⟨fun x ↦ (gX x)⁻¹, gX.continuous.inv₀ hg_ne⟩
    have hmul : gX * invGX = 1 := by
      ext x
      exact mul_inv_cancel₀ (hg_ne x)
    have hprod_eval : χ gX * χ invGX = 1 := by
      rw [← map_mul, hmul, map_one]
    have hval_gX : (χ gX : OnePoint ℝ) = stoneRealExt gX p.val := by
      have h1 : χ gX = upsilonARestrictHom (⊤ : Subring C(X, ℝ)) ⟨gX, trivial⟩ p := by
        simpa [χ', eTop] using hp ⟨gX, trivial⟩
      rw [h1, coe_upsilonARestrictHom_apply]
    have heq_ext : stoneRealExt gX =
        (⟨(↑), OnePoint.continuous_coe⟩ : C(ℝ, OnePoint ℝ)).comp g := by
      refine DFunLike.coe_injective (stoneCech_hom_ext (stoneRealExt gX).continuous
        (OnePoint.continuous_coe.comp g.continuous) (funext fun x ↦ ?_))
      simp [gX, stoneRealExt_stoneCechUnit]
    have hgp : (g p.val : OnePoint ℝ) = (χ gX : OnePoint ℝ) := by
      have := congrArg (fun k : C(StoneCech X, OnePoint ℝ) ↦ k p.val) heq_ext
      exact this.symm.trans hval_gX.symm
    have hgp_real : g p.val = χ gX := OnePoint.coe_injective hgp
    intro h0
    rw [← hgp_real, h0, zero_mul] at hprod_eval
    exact zero_ne_one hprod_eval
  obtain ⟨x, hx⟩ := hp_range
  refine ⟨x, fun f ↦ ?_, fun y hy ↦ ?_⟩
  · have hf' : χ f = upsilonARestrictHom (⊤ : Subring C(X, ℝ)) ⟨f, trivial⟩ p := by
      simpa [χ', eTop] using hp ⟨f, trivial⟩
    have hp_eq : p = ⟨stoneCechUnit x, stoneCechUnit_mem_upsilonA _ x⟩ := Subtype.ext hx.symm
    rw [hf', hp_eq, upsilonARestrictHom_apply_stoneCechUnit]
  · have hq_eq : (⟨stoneCechUnit y, stoneCechUnit_mem_upsilonA _ y⟩ :
        upsilonA (⊤ : Subring C(X, ℝ))) = p := by
      apply hp_uniq
      intro f
      simpa [χ', eTop] using hy f.val
    have hsc : stoneCechUnit y = stoneCechUnit x :=
      (congrArg Subtype.val hq_eq).trans hx.symm
    exact isEmbedding_stoneCechUnit.injective hsc

/-- Continuity of a map $\tau \colon Y \to X$ realizing a ring homomorphism
$e \colon C(X, \mathbb{R}) \to+* C(Y, \mathbb{R})$ via $e(f)(y) = f(\tau(y))$ when $X$ is
Tychonoff. -/
theorem continuous_of_eval_ringHom {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T35Space X] [TopologicalSpace Y]
    (e : C(X, ℝ) →+* C(Y, ℝ)) (τ : Y → X)
    (hτ : ∀ (y : Y) (f : C(X, ℝ)), e f y = f (τ y)) : Continuous τ := by
  rw [continuous_iff_continuousAt]
  intro y
  rw [ContinuousAt, tendsto_nhds]
  intro U hUo hτyU
  obtain ⟨u, huc, hux, huUc⟩ :=
    CompletelyRegularSpace.completely_regular_isOpen (τ y) U hUo hτyU
  let f : C(X, ℝ) := ⟨fun x ↦ (u x : ℝ), continuous_subtypeVal.comp huc⟩
  have hmem : y ∈ {z : Y | e f z < 1 / 2} := by
    change e f y < 1 / 2
    rw [hτ y f]
    change (u (τ y) : ℝ) < 1 / 2
    rw [hux]
    norm_num
  have hopen : IsOpen {z : Y | e f z < 1 / 2} := isOpen_lt (e f).continuous continuous_const
  filter_upwards [hopen.mem_nhds hmem] with z hz
  by_contra hzU
  have h1 : f (τ z) = 1 := congrArg Subtype.val (huUc hzU)
  have hlt : e f z < 1 / 2 := hz
  rw [hτ z f, h1] at hlt
  linarith

/-- **Hewitt's isomorphism theorem** (explicit homeomorphism): given a ring isomorphism
`e : C(X, ℝ) ≃+* C(Y, ℝ)` between realcompact spaces $X$ and $Y$, there is a canonical
homeomorphism $X \simeq_{\mathrm{t}} Y$ realizing $e$ as precomposition with its inverse. -/
noncomputable def homeomorphOfRealRingEquiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (hX : TopologicalSpace.IsRealcompactSpace X) (hY : TopologicalSpace.IsRealcompactSpace Y)
    (e : C(X, ℝ) ≃+* C(Y, ℝ)) : X ≃ₜ Y := by
  classical
  have : T35Space X := hX.t35Space
  have : T35Space Y := hY.t35Space
  let χY : Y → C(X, ℝ) →+* ℝ := fun y ↦
    ((ContinuousMap.evalAlgHom ℝ ℝ y).toRingHom).comp e.toRingHom
  let χX : X → C(Y, ℝ) →+* ℝ := fun x ↦
    ((ContinuousMap.evalAlgHom ℝ ℝ x).toRingHom).comp e.symm.toRingHom
  have exτ : ∀ y : Y, ∃! x : X, ∀ f : C(X, ℝ), χY y f = f x := fun y ↦
    existsUnique_point_of_ringHom_of_isRealcompact hX (χY y)
  have exσ : ∀ x : X, ∃! y : Y, ∀ g : C(Y, ℝ), χX x g = g y := fun x ↦
    existsUnique_point_of_ringHom_of_isRealcompact hY (χX x)
  let τ : Y → X := fun y ↦ (exτ y).choose
  let σ : X → Y := fun x ↦ (exσ x).choose
  have hτ : ∀ (y : Y) (f : C(X, ℝ)), e f y = f (τ y) := fun y ↦ (exτ y).choose_spec.1
  have hσ : ∀ (x : X) (g : C(Y, ℝ)), e.symm g x = g (σ x) := fun x ↦ (exσ x).choose_spec.1
  have hστ : ∀ y : Y, σ (τ y) = y := fun y ↦ by
    apply (exσ (τ y)).unique
    · exact hσ (τ y)
    · intro g
      change e.symm g (τ y) = g y
      rw [← hτ y (e.symm g), e.apply_symm_apply]
  have hτσ : ∀ x : X, τ (σ x) = x := fun x ↦ by
    apply (exτ (σ x)).unique
    · exact hτ (σ x)
    · intro f
      change e f (σ x) = f x
      rw [← hσ x (e f), e.symm_apply_apply]
  exact
    { toFun := σ
      invFun := τ
      left_inv := hτσ
      right_inv := hστ
      continuous_toFun := continuous_of_eval_ringHom e.symm.toRingHom σ hσ
      continuous_invFun := continuous_of_eval_ringHom e.toRingHom τ hτ }

/-- Pulling back a function along `homeomorphOfRealRingEquiv` recovers the ring isomorphism `e`. -/
@[simp, grind =]
theorem apply_homeomorphOfRealRingEquiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (hX : TopologicalSpace.IsRealcompactSpace X) (hY : TopologicalSpace.IsRealcompactSpace Y)
    (e : C(X, ℝ) ≃+* C(Y, ℝ)) (f : C(X, ℝ)) (x : X) :
    e f (homeomorphOfRealRingEquiv hX hY e x) = f x := by
  have heq := congrArg (fun k : C(X, ℝ) ↦ k x) (e.symm_apply_apply f)
  change (e.symm (e f)) x = f x at heq
  let χX : X → C(Y, ℝ) →+* ℝ := fun z ↦
    ((ContinuousMap.evalAlgHom ℝ ℝ z).toRingHom).comp e.symm.toRingHom
  have exσ : ∀ z : X, ∃! y : Y, ∀ g : C(Y, ℝ), χX z g = g y := fun z ↦
    existsUnique_point_of_ringHom_of_isRealcompact hY (χX z)
  have hspec := (exσ x).choose_spec.1 (e f)
  change (e.symm (e f)) x = e f (homeomorphOfRealRingEquiv hX hY e x) at hspec
  exact hspec.symm.trans heq

/-- **Ray's isomorphism theorem** (explicit homeomorphism): given a semiring isomorphism
`ψ : C(X, ℝ≥0) ≃+* C(Y, ℝ≥0)` between realcompact spaces $X$ and $Y$, there is a canonical
homeomorphism $X \simeq_{\mathrm{t}} Y$. -/
noncomputable def homeomorphOfNNRealRingEquiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (hX : TopologicalSpace.IsRealcompactSpace X) (hY : TopologicalSpace.IsRealcompactSpace Y)
    (ψ : C(X, ℝ≥0) ≃+* C(Y, ℝ≥0)) : X ≃ₜ Y :=
  homeomorphOfRealRingEquiv hX hY (nnrealEquivToRing ψ)

/-- Pulling back a function along `homeomorphOfNNRealRingEquiv` recovers the semiring isomorphism
`ψ`. -/
@[simp, grind =]
theorem apply_homeomorphOfNNRealRingEquiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (hX : TopologicalSpace.IsRealcompactSpace X) (hY : TopologicalSpace.IsRealcompactSpace Y)
    (ψ : C(X, ℝ≥0) ≃+* C(Y, ℝ≥0)) (f : C(X, ℝ≥0)) (x : X) :
    ψ f (homeomorphOfNNRealRingEquiv hX hY ψ x) = f x := by
  apply NNReal.coe_injective
  have hreal := apply_homeomorphOfRealRingEquiv hX hY (nnrealEquivToRing ψ) (nnrealToRealHom f) x
  rwa [nnrealEquivToRing_nnrealToRealHom] at hreal

private def realRingEquivOfHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) : C(X, ℝ) ≃+* C(Y, ℝ) where
  toFun f := f.comp ⟨h.symm, h.symm.continuous⟩
  invFun g := g.comp ⟨h, h.continuous⟩
  left_inv f := by ext x; simp
  right_inv g := by ext y; simp
  map_mul' f₁ f₂ := by ext y; simp
  map_add' f₁ f₂ := by ext y; simp

/-- **Hewitt's isomorphism theorem**: realcompact spaces $X$ and $Y$ are homeomorphic if and only
if $C(X, \mathbb{R}) \simeq+* C(Y, \mathbb{R})$. -/
theorem nonempty_homeomorph_iff_nonempty_realRingEquiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (hX : TopologicalSpace.IsRealcompactSpace X) (hY : TopologicalSpace.IsRealcompactSpace Y) :
    Nonempty (X ≃ₜ Y) ↔ Nonempty (C(X, ℝ) ≃+* C(Y, ℝ)) :=
  ⟨fun ⟨h⟩ ↦ ⟨realRingEquivOfHomeomorph h⟩, fun ⟨e⟩ ↦ ⟨homeomorphOfRealRingEquiv hX hY e⟩⟩

/-- **Ray's isomorphism theorem**: realcompact spaces $X$ and $Y$ are homeomorphic if and only if
$C(X, \mathbb{R}_{\ge 0}) \simeq+* C(Y, \mathbb{R}_{\ge 0})$. -/
theorem nonempty_homeomorph_iff_nonempty_nnrealRingEquiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    (hX : TopologicalSpace.IsRealcompactSpace X) (hY : TopologicalSpace.IsRealcompactSpace Y) :
    Nonempty (X ≃ₜ Y) ↔ Nonempty (C(X, ℝ≥0) ≃+* C(Y, ℝ≥0)) :=
  (nonempty_homeomorph_iff_nonempty_realRingEquiv hX hY).trans
    nonempty_realRingEquiv_iff_nonempty_nnrealRingEquiv

/-- Concrete sharpness witness for Ray's isomorphism theorem: $C_+(\mathbb{R})$ and $C_+([0, 1])$
are non-isomorphic as semirings because $\mathbb{R}$ and $[0, 1]$ are realcompact and
non-homeomorphic ($\mathbb{R}$ is non-compact). -/
theorem not_nonempty_nnrealRingEquiv_real_Icc :
    ¬ Nonempty (C(ℝ, ℝ≥0) ≃+* C(Set.Icc (0 : ℝ) 1, ℝ≥0)) := by
  rintro ⟨ψ⟩
  have hIcc : TopologicalSpace.IsRealcompactSpace (Set.Icc (0 : ℝ) 1) :=
    TopologicalSpace.IsRealcompactSpace.of_compactSpace
  let e := homeomorphOfNNRealRingEquiv TopologicalSpace.isRealcompactSpace_real hIcc ψ
  have : CompactSpace ℝ := e.symm.compactSpace
  exact Real.not_isPseudocompact TopologicalSpace.IsPseudocompact.of_compactSpace

end RealcompactIsomorphism

end ContinuousMap

