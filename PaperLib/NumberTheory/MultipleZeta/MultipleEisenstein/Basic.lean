module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Defs

import Mathlib.NumberTheory.ModularForms.EisensteinSeries.UniformConvergence
import PaperLib.NumberTheory.MultipleZeta.EulerSum

/-!
# Multiple Eisenstein Series, Positive-Cone Lattice Order, and Convergence

This module develops the foundational lattice-order and convergence theory of multiple Eisenstein
series following Gangl--Kaneko--Zagier and Bachmann--Tasaka:

- `PaperLib.MultipleEisenstein.isPosCone` and `PaperLib.MultipleEisenstein.latticeGt`: the
  positive-cone predicate $z \in \mathbb{H} \cup \mathbb{R}_{>0}$ and the strict lattice order
  $\lambda_1 \succ \lambda_2 \iff \lambda_1 - \lambda_2 \in \mathbb{H} \cup \mathbb{R}_{>0}$ on
  $\mathbb{C}$.
- `PaperLib.MultipleEisenstein.eisLattice`: the canonical $\mathbb{Z}$-linear lattice map
  $(m, n) \mapsto m\tau + n$ from $\mathbb{Z} \times \mathbb{Z}$ into $\mathbb{C}$ for
  $\tau \in \mathbb{H}$, together with its equivalence between `latticeGt` / `isPosCone` and the
  lexicographic order on $\mathbb{Z} \times \mathbb{Z}$.
- `PaperLib.MultipleEisenstein.multipleEisensteinSeries`,
  `PaperLib.MultipleEisenstein.singleEisenstein`, and
  `PaperLib.MultipleEisenstein.doubleEisenstein`: multiple Eisenstein series
  $G_{k_1, \dots, k_r}(\tau) = \sum_{\lambda_1 \succ \dots \succ \lambda_r \succ 0}
  \lambda_1^{-k_1} \cdots \lambda_r^{-k_r}$ of arbitrary depth, along with depth-$0$, depth-$1$,
  and depth-$2$ specializations.
- `PaperLib.MultipleEisenstein.summable_norm_multipleEisensteinSeries`: unconditional absolute
  summability for arbitrary depth $r \ge 0$ whenever $k_1 \ge 3$ and $k_2, \dots, k_r \ge 2$, proved
  by horizontal-row bounds $\sum_{n \in \mathbb{Z}} |m\tau + n|^{-k} \le C_k(\tau)\,m^{-(k-1)}$
  and reduction to `MultipleZeta.summable_multipleZetaStar` and
  `MultipleZeta.summable_multipleZeta`.

## Main declarations

- `PaperLib.MultipleEisenstein.isPosCone`, `PaperLib.MultipleEisenstein.latticeGt`,
  `PaperLib.MultipleEisenstein.eisLattice`
- `PaperLib.MultipleEisenstein.multipleEisensteinSeries`,
  `PaperLib.MultipleEisenstein.singleEisenstein`, `PaperLib.MultipleEisenstein.doubleEisenstein`
- `PaperLib.MultipleEisenstein.summable_norm_multipleEisensteinSeries`,
  `PaperLib.MultipleEisenstein.summable_multipleEisensteinSeries`

## References

* Herbert Gangl, Masanobu Kaneko, and Don Zagier, *Double Zeta Values and Modular Forms*, in
  *Automorphic Forms and Zeta Functions*, World Scientific, 2006, `doi:10.1142/9789812774415_0004`.
* Henrik Bachmann and Ulf Kühn, *The algebra of generating functions for multiple divisor sums and
  applications to multiple zeta values*, The Ramanujan Journal **40** (2015), no. 3, 605–648,
  `doi:10.1007/s11139-015-9707-7`.
* Henrik Bachmann, *The algebra of bi-brackets and regularized multiple Eisenstein series*, Journal
  of Number Theory **200** (2019), 260–294, `doi:10.1016/j.jnt.2018.12.006`.
* Tom M. Apostol, *Modular Functions and Dirichlet Series in Number Theory*, Graduate Texts in
  Mathematics, Springer New York, 1990, `doi:10.1007/978-1-4612-0999-7`.
* Jianqiang Zhao, *Multiple Zeta Functions, Multiple Polylogarithms and Their Special Values*,
  Series on Number Theory and Its Applications, World Scientific, 2015, `doi:10.1142/9634`.
* Henrik Bachmann, *A Weighted Sum Formula for Double Eisenstein Series*, arXiv:2607.21358
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Complex UpperHalfPlane Filter Finset
open scoped Topology UpperHalfPlane

namespace PaperLib.MultipleEisenstein

/-! ### Section 1: Positive Cone, Lattice Order, and Lexicographic Equivalence -/

section LatticeOrder

/-- The positive cone $\mathbb{H} \cup \mathbb{R}_{>0} \subset \mathbb{C}$ consisting of complex
numbers with positive imaginary part, or zero imaginary part and positive real part. -/
def isPosCone (z : ℂ) : Prop :=
  0 < z.im ∨ (z.im = 0 ∧ 0 < z.re)

/-- Explicit definition of `PaperLib.MultipleEisenstein.isPosCone`. -/
theorem isPosCone_def (z : ℂ) :
    isPosCone z = (0 < z.im ∨ (z.im = 0 ∧ 0 < z.re)) := by rfl

/-- Characterization of `PaperLib.MultipleEisenstein.isPosCone`. -/
@[grind =]
theorem isPosCone_iff (z : ℂ) :
    isPosCone z ↔ 0 < z.im ∨ (z.im = 0 ∧ 0 < z.re) := Iff.rfl

/-- Strict order $\lambda_1 \succ \lambda_2$ on $\mathbb{C}$ defined by
$\lambda_1 - \lambda_2 \in \mathbb{H} \cup \mathbb{R}_{>0}$. -/
def latticeGt (x y : ℂ) : Prop :=
  isPosCone (x - y)

/-- Explicit definition of `PaperLib.MultipleEisenstein.latticeGt`. -/
theorem latticeGt_def (x y : ℂ) : latticeGt x y = isPosCone (x - y) := by rfl

/-- Characterization of `PaperLib.MultipleEisenstein.latticeGt`. -/
@[grind =]
theorem latticeGt_iff (x y : ℂ) :
    latticeGt x y ↔ isPosCone (x - y) := Iff.rfl

/-- An element of the positive cone is nonzero. -/
theorem ne_zero_of_isPosCone {z : ℂ} (hz : isPosCone z) : z ≠ 0 := by
  intro h0
  rw [isPosCone_iff, h0] at hz
  simp at hz

/-- Positive cone elements are closed under addition. -/
theorem isPosCone_add {x y : ℂ} (hx : isPosCone x) (hy : isPosCone y) :
    isPosCone (x + y) := by
  rw [isPosCone_iff] at hx hy ⊢
  rcases hx with hxim | ⟨hxim, hxre⟩ <;> rcases hy with hyim | ⟨hyim, hyre⟩
  · exact Or.inl (by simp [add_pos hxim hyim])
  · exact Or.inl (by simp [hxim, hyim])
  · exact Or.inl (by simp [hxim, hyim])
  · exact Or.inr ⟨by simp [hxim, hyim], by simp [add_pos hxre hyre]⟩

/-- Irreflexivity of `PaperLib.MultipleEisenstein.latticeGt`. -/
theorem latticeGt_irrefl (x : ℂ) : ¬ latticeGt x x := by
  rw [latticeGt_iff, sub_self, isPosCone_iff]
  simp

/-- Transitivity of `PaperLib.MultipleEisenstein.latticeGt`. -/
theorem latticeGt_trans {x y z : ℂ} (hxy : latticeGt x y) (hyz : latticeGt y z) :
    latticeGt x z := by
  rw [latticeGt_iff] at hxy hyz ⊢
  simpa only [sub_add_sub_cancel] using isPosCone_add hxy hyz

/-- The lattice embedding $(m, n) \mapsto m\tau + n$ from $\mathbb{Z} \times \mathbb{Z}$ into
$\mathbb{C}$ for $\tau \in \mathbb{H}$. -/
noncomputable def eisLattice (τ : ℍ) (p : ℤ × ℤ) : ℂ :=
  (p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ)

/-- Explicit formula for `PaperLib.MultipleEisenstein.eisLattice`. -/
@[grind =]
theorem eisLattice_apply (τ : ℍ) (p : ℤ × ℤ) :
    eisLattice τ p = (p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ) := by rfl

/-- Additivity of `PaperLib.MultipleEisenstein.eisLattice`. -/
@[simp]
theorem eisLattice_add (τ : ℍ) (p q : ℤ × ℤ) :
    eisLattice τ (p + q) = eisLattice τ p + eisLattice τ q := by
  simp only [eisLattice_apply, Prod.fst_add, Prod.snd_add, Int.cast_add]
  ring

/-- Subtraction compatibility of `PaperLib.MultipleEisenstein.eisLattice`. -/
@[simp]
theorem eisLattice_sub (τ : ℍ) (p q : ℤ × ℤ) :
    eisLattice τ (p - q) = eisLattice τ p - eisLattice τ q := by
  simp only [eisLattice_apply, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  ring

/-- Value of `PaperLib.MultipleEisenstein.eisLattice` at `(0, 0)`. -/
@[simp]
theorem eisLattice_zero (τ : ℍ) : eisLattice τ 0 = 0 := by
  simp [eisLattice_apply]

/-- Injectivity of `PaperLib.MultipleEisenstein.eisLattice` for any $\tau \in \mathbb{H}$. -/
theorem eisLattice_injective (τ : ℍ) : Function.Injective (eisLattice τ) := by
  intro p q hpq
  have him : (p.1 : ℝ) * τ.im = (q.1 : ℝ) * τ.im := by
    have h := congrArg Complex.im hpq
    simpa [eisLattice_apply] using h
  have h1 : p.1 = q.1 := by
    exact_mod_cast mul_right_cancel₀ τ.im_pos.ne' him
  have hre : (p.2 : ℝ) = (q.2 : ℝ) := by
    have h := congrArg Complex.re hpq
    simpa [eisLattice_apply, h1] using h
  exact Prod.ext h1 (Int.cast_injective hre)

/-- Nonvanishing of `PaperLib.MultipleEisenstein.eisLattice` on nonzero lattice pairs. -/
theorem eisLattice_ne_zero {τ : ℍ} {p : ℤ × ℤ} (hp : p ≠ 0) :
    eisLattice τ p ≠ 0 := by
  intro h0
  apply hp
  exact eisLattice_injective τ (h0.trans (eisLattice_zero τ).symm)

/-- Membership in the $\mathbb{Z}\tau + \mathbb{Z}$ lattice image. -/
theorem mem_range_eisLattice_iff {τ : ℍ} {z : ℂ} :
    z ∈ Set.range (eisLattice τ) ↔ ∃ m n : ℤ, z = (m : ℂ) * (τ : ℂ) + (n : ℂ) := by
  constructor
  · rintro ⟨⟨m, n⟩, rfl⟩
    exact ⟨m, n, rfl⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨(m, n), rfl⟩

/-- `PaperLib.MultipleEisenstein.eisLattice` agrees with `EisensteinSeries.eisSummand` up to
index order and power inversion. -/
theorem one_div_eisLattice_pow_eq_eisSummand (τ : ℍ) (p : ℤ × ℤ) (k : ℕ) :
    1 / (eisLattice τ p) ^ k = EisensteinSeries.eisSummand k ![p.1, p.2] τ := by
  simp [eisLattice_apply, EisensteinSeries.eisSummand, zpow_neg]

/-- Characterization of `isPosCone (eisLattice τ p)` via lexicographic positivity on
$\mathbb{Z} \times \mathbb{Z}$. -/
@[grind =]
theorem isPosCone_eisLattice_iff (τ : ℍ) (p : ℤ × ℤ) :
    isPosCone (eisLattice τ p) ↔ toLex (0, 0) < toLex p := by
  rw [isPosCone_iff, eisLattice_apply, Prod.Lex.toLex_lt_toLex]
  have him : (((p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ)).im) = (p.1 : ℝ) * τ.im := by simp
  have hre_of_zero : p.1 = 0 → (((p.1 : ℂ) * (τ : ℂ) + (p.2 : ℂ)).re) = (p.2 : ℝ) := by
    intro h0; simp [h0]
  rw [him]
  constructor
  · rintro (h | ⟨him0, hre⟩)
    · left
      exact_mod_cast (mul_pos_iff_of_pos_right τ.im_pos).mp h
    · have hp1 : p.1 = 0 := by
        exact_mod_cast (mul_eq_zero.mp him0).resolve_right τ.im_pos.ne'
      right
      refine ⟨hp1.symm, ?_⟩
      rw [hre_of_zero hp1] at hre
      exact_mod_cast hre
  · rintro (h | ⟨hp1, hp2⟩)
    · left
      exact mul_pos (Int.cast_pos.mpr h) τ.im_pos
    · right
      have hp1' : p.1 = 0 := hp1.symm
      refine ⟨by simp [hp1'], ?_⟩
      rw [hre_of_zero hp1']
      exact Int.cast_pos.mpr hp2

/-- Characterization of `latticeGt (eisLattice τ p) (eisLattice τ q)` via lexicographic order on
$\mathbb{Z} \times \mathbb{Z}$. -/
@[grind =]
theorem latticeGt_eisLattice_iff (τ : ℍ) (p q : ℤ × ℤ) :
    latticeGt (eisLattice τ p) (eisLattice τ q) ↔ toLex q < toLex p := by
  rw [latticeGt_iff, ← eisLattice_sub, isPosCone_eisLattice_iff, Prod.Lex.toLex_lt_toLex,
    Prod.Lex.toLex_lt_toLex]
  simp only [Prod.fst_sub, Prod.snd_sub, sub_pos, sub_eq_zero, eq_comm]

/-- Positive-cone lattice points satisfy `eisLattice τ p ≠ 0`. -/
theorem eisLattice_ne_zero_of_isPosCone {τ : ℍ} {p : ℤ × ℤ}
    (hp : isPosCone (eisLattice τ p)) : eisLattice τ p ≠ 0 :=
  ne_zero_of_isPosCone hp

end LatticeOrder

/-! ### Section 2: Multiple Eisenstein Series Definition and Depth Specializations -/

section MultipleEisensteinDef

/-- The multiple Eisenstein series
$$G_{k_1, \dots, k_r}(\tau) = \sum_{\substack{\lambda_1, \dots, \lambda_r \in \mathbb{Z}\tau +
\mathbb{Z} \\ \lambda_1 \succ \cdots \succ \lambda_r \succ 0}}
\frac{1}{\lambda_1^{k_1} \cdots \lambda_r^{k_r}}$$
for $\tau \in \mathbb{H}$ and weights $k = [k_1, \dots, k_r]$. -/
noncomputable def multipleEisensteinSeries (k : List ℕ) (τ : ℍ) : ℂ :=
  ∑' p : {p : Fin k.length → ℤ × ℤ //
    (∀ ⦃i j : Fin k.length⦄, i < j →
      latticeGt (eisLattice τ (p i)) (eisLattice τ (p j))) ∧
      ∀ i : Fin k.length, isPosCone (eisLattice τ (p i))},
    ∏ i : Fin k.length, 1 / (eisLattice τ (p.val i)) ^ k[i]

/-- Definitional expansion of `PaperLib.MultipleEisenstein.multipleEisensteinSeries`. -/
theorem multipleEisensteinSeries_def (k : List ℕ) (τ : ℍ) :
    multipleEisensteinSeries k τ =
      ∑' p : {p : Fin k.length → ℤ × ℤ //
        (∀ ⦃i j : Fin k.length⦄, i < j →
          latticeGt (eisLattice τ (p i)) (eisLattice τ (p j))) ∧
          ∀ i : Fin k.length, isPosCone (eisLattice τ (p i))},
        ∏ i : Fin k.length, 1 / (eisLattice τ (p.val i)) ^ k[i] := by rfl

/-- Depth-$1$ multiple Eisenstein series $G_k(\tau) = \sum_{\lambda \succ 0} \lambda^{-k}$. -/
noncomputable def singleEisenstein (k : ℕ) (τ : ℍ) : ℂ :=
  multipleEisensteinSeries [k] τ

/-- Explicit depth-$1$ expansion of `PaperLib.MultipleEisenstein.singleEisenstein`. -/
theorem singleEisenstein_def (k : ℕ) (τ : ℍ) :
    singleEisenstein k τ = multipleEisensteinSeries [k] τ := by rfl

/-- Depth-$2$ multiple Eisenstein series
$G_{a,b}(\tau) = \sum_{\lambda_1 \succ \lambda_2 \succ 0} \lambda_1^{-a} \lambda_2^{-b}$. -/
noncomputable def doubleEisenstein (a b : ℕ) (τ : ℍ) : ℂ :=
  multipleEisensteinSeries [a, b] τ

/-- Explicit depth-$2$ expansion of `PaperLib.MultipleEisenstein.doubleEisenstein`. -/
theorem doubleEisenstein_def (a b : ℕ) (τ : ℍ) :
    doubleEisenstein a b τ = multipleEisensteinSeries [a, b] τ := by rfl

/-- Equivalence between strictly $\succ$-decreasing positive lattice tuples of length $r$ and
strictly lexicographically antitone positive tuples in $\mathbb{Z} \times \mathbb{Z}$. -/
def eisChainLexEquiv (r : ℕ) (τ : ℍ) :
    {p : Fin r → ℤ × ℤ //
      (∀ ⦃i j : Fin r⦄, i < j → latticeGt (eisLattice τ (p i)) (eisLattice τ (p j))) ∧
        ∀ i : Fin r, isPosCone (eisLattice τ (p i))} ≃
      {p : Fin r → ℤ × ℤ // StrictAnti (toLex ∘ p) ∧ ∀ i : Fin r, toLex (0, 0) < toLex (p i)} where
  toFun p := ⟨p.val, fun _ _ hij ↦ (latticeGt_eisLattice_iff τ _ _).mp (p.property.1 hij),
    fun i ↦ (isPosCone_eisLattice_iff τ _).mp (p.property.2 i)⟩
  invFun p := ⟨p.val, fun _ _ hij ↦ (latticeGt_eisLattice_iff τ _ _).mpr (p.property.1 hij),
    fun i ↦ (isPosCone_eisLattice_iff τ _).mpr (p.property.2 i)⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma eisChainLexEquiv_apply_val (r : ℕ) (τ : ℍ)
    (p : {p : Fin r → ℤ × ℤ //
      (∀ ⦃i j : Fin r⦄, i < j → latticeGt (eisLattice τ (p i)) (eisLattice τ (p j))) ∧
        ∀ i : Fin r, isPosCone (eisLattice τ (p i))}) :
    (eisChainLexEquiv r τ p).val = p.val := by rfl

@[simp]
lemma eisChainLexEquiv_symm_apply_val (r : ℕ) (τ : ℍ)
    (p : {p : Fin r → ℤ × ℤ //
      StrictAnti (toLex ∘ p) ∧ ∀ i : Fin r, toLex (0, 0) < toLex (p i)}) :
    ((eisChainLexEquiv r τ).symm p).val = p.val := by rfl

/-- Equivalence between strictly $\succ$-decreasing positive tuples in
$\mathbb{Z} \times \mathbb{Z}$ and strictly $\succ$-decreasing positive tuples in
$\mathbb{Z}\tau + \mathbb{Z} \subset \mathbb{C}$. -/
noncomputable def eisChainLatticeEquiv (r : ℕ) (τ : ℍ) :
    {p : Fin r → ℤ × ℤ //
      (∀ ⦃i j : Fin r⦄, i < j → latticeGt (eisLattice τ (p i)) (eisLattice τ (p j))) ∧
        ∀ i : Fin r, isPosCone (eisLattice τ (p i))} ≃
      {ls : Fin r → Set.range (eisLattice τ) //
        (∀ ⦃i j : Fin r⦄, i < j → latticeGt (ls i).val (ls j).val) ∧
          ∀ i : Fin r, isPosCone (ls i).val} :=
  let e : (ℤ × ℤ) ≃ Set.range (eisLattice τ) :=
    Equiv.ofInjective (eisLattice τ) (eisLattice_injective τ)
  { toFun p := ⟨fun i ↦ e (p.val i), p.property.1, p.property.2⟩
    invFun ls :=
      let hval (x : Set.range (eisLattice τ)) : eisLattice τ (e.symm x) = x.val :=
        congrArg Subtype.val (e.apply_symm_apply x)
      ⟨fun i ↦ e.symm (ls.val i),
        fun i j hij ↦ by simpa only [hval] using ls.property.1 hij,
        fun i ↦ by simpa only [hval] using ls.property.2 i⟩
    left_inv p := Subtype.ext (funext fun i ↦ e.symm_apply_apply (p.val i))
    right_inv ls := Subtype.ext (funext fun i ↦ e.apply_symm_apply (ls.val i)) }

/-- Lexicographic series expression for `PaperLib.MultipleEisenstein.multipleEisensteinSeries`. -/
theorem multipleEisensteinSeries_eq_tsum_lex (k : List ℕ) (τ : ℍ) :
    multipleEisensteinSeries k τ =
      ∑' p : {p : Fin k.length → ℤ × ℤ //
        StrictAnti (toLex ∘ p) ∧ ∀ i : Fin k.length, toLex (0, 0) < toLex (p i)},
        ∏ i : Fin k.length, 1 / (eisLattice τ (p.val i)) ^ k[i] := by
  rw [multipleEisensteinSeries_def, ← (eisChainLexEquiv k.length τ).symm.tsum_eq]
  rfl

/-- Intrinsic $\mathbb{Z}\tau + \mathbb{Z}$ lattice series expression for
`PaperLib.MultipleEisenstein.multipleEisensteinSeries`. -/
theorem multipleEisensteinSeries_eq_tsum_lattice (k : List ℕ) (τ : ℍ) :
    multipleEisensteinSeries k τ =
      ∑' ls : {ls : Fin k.length → Set.range (eisLattice τ) //
        (∀ ⦃i j : Fin k.length⦄, i < j → latticeGt (ls i).val (ls j).val) ∧
          ∀ i : Fin k.length, isPosCone (ls i).val},
        ∏ i : Fin k.length, 1 / (ls.val i).val ^ k[i] := by
  rw [multipleEisensteinSeries_def, ← (eisChainLatticeEquiv k.length τ).tsum_eq]
  rfl

/-- Empty-depth evaluation: $G_{\varnothing}(\tau) = 1$. -/
@[simp, grind =]
theorem multipleEisensteinSeries_nil (τ : ℍ) :
    multipleEisensteinSeries [] τ = 1 := by
  rw [multipleEisensteinSeries_eq_tsum_lex]
  dsimp only [List.length_nil]
  let e : {p : Fin 0 → ℤ × ℤ //
      StrictAnti (toLex ∘ p) ∧ ∀ i : Fin 0, toLex (0, 0) < toLex (p i)} ≃ Unit :=
    { toFun _ := ()
      invFun _ := ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
      left_inv p := Subtype.ext (funext fun i ↦ i.elim0)
      right_inv _ := rfl }
  rw [← e.symm.tsum_eq, tsum_fintype]
  simp

/-- Equivalence for depth-$1$ positive lattice pairs. -/
private def lexFinOneEquiv :
    {p : Fin 1 → ℤ × ℤ //
      StrictAnti (toLex ∘ p) ∧ ∀ i : Fin 1, toLex (0, 0) < toLex (p i)} ≃
      {p : ℤ × ℤ // toLex (0, 0) < toLex p} where
  toFun p := ⟨p.val 0, p.property.2 0⟩
  invFun q := ⟨fun _ ↦ q.val, fun i j hij ↦ absurd
      (Subsingleton.elim i j) hij.ne, fun _ ↦ q.property⟩
  left_inv p := Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i])
  right_inv _ := rfl

/-- Depth-$1$ series expression for `PaperLib.MultipleEisenstein.singleEisenstein`. -/
theorem singleEisenstein_eq_tsum (k : ℕ) (τ : ℍ) :
    singleEisenstein k τ =
      ∑' p : {p : ℤ × ℤ // isPosCone (eisLattice τ p)}, 1 / (eisLattice τ p.val) ^ k := by
  rw [singleEisenstein_def, multipleEisensteinSeries_eq_tsum_lex]
  dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
  let ePos : {p : ℤ × ℤ // toLex (0, 0) < toLex p} ≃
      {p : ℤ × ℤ // isPosCone (eisLattice τ p)} :=
    { toFun p := ⟨p.val, (isPosCone_eisLattice_iff τ p.val).mpr p.property⟩
      invFun p := ⟨p.val, (isPosCone_eisLattice_iff τ p.val).mp p.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [← (lexFinOneEquiv.trans ePos).symm.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  rw [Fin.prod_univ_one]
  rfl

/-- Equivalence for depth-$2$ strictly decreasing positive lattice pairs. -/
private def lexFinTwoEquiv :
    {p : Fin 2 → ℤ × ℤ //
      StrictAnti (toLex ∘ p) ∧ ∀ i : Fin 2, toLex (0, 0) < toLex (p i)} ≃
      {pq : (ℤ × ℤ) × (ℤ × ℤ) // toLex pq.2 < toLex pq.1 ∧ toLex (0, 0) < toLex pq.2} where
  toFun p := ⟨(p.val 0, p.val 1), p.property.1 (by decide : (0 : Fin 2) < 1), p.property.2 1⟩
  invFun pq :=
    ⟨![pq.val.1, pq.val.2],
      fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [pq.property.1],
      fun i ↦ by
        fin_cases i
        · exact lt_trans pq.property.2 pq.property.1
        · exact pq.property.2⟩
  left_inv p := Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
  right_inv _ := rfl

/-- Depth-$2$ series expression for `PaperLib.MultipleEisenstein.doubleEisenstein`. -/
theorem doubleEisenstein_eq_tsum (a b : ℕ) (τ : ℍ) :
    doubleEisenstein a b τ =
      ∑' pq : {pq : (ℤ × ℤ) × (ℤ × ℤ) //
        latticeGt (eisLattice τ pq.1) (eisLattice τ pq.2) ∧ isPosCone (eisLattice τ pq.2)},
        1 / ((eisLattice τ pq.val.1) ^ a * (eisLattice τ pq.val.2) ^ b) := by
  rw [doubleEisenstein_def, multipleEisensteinSeries_eq_tsum_lex]
  dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
  let ePos : {pq : (ℤ × ℤ) × (ℤ × ℤ) // toLex pq.2 < toLex pq.1 ∧ toLex (0, 0) < toLex pq.2} ≃
      {pq : (ℤ × ℤ) × (ℤ × ℤ) //
        latticeGt (eisLattice τ pq.1) (eisLattice τ pq.2) ∧ isPosCone (eisLattice τ pq.2)} :=
    { toFun pq := ⟨pq.val, (latticeGt_eisLattice_iff τ _ _).mpr pq.property.1,
        (isPosCone_eisLattice_iff τ _).mpr pq.property.2⟩
      invFun pq := ⟨pq.val, (latticeGt_eisLattice_iff τ _ _).mp pq.property.1,
        (isPosCone_eisLattice_iff τ _).mp pq.property.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [← (lexFinTwoEquiv.trans ePos).symm.tsum_eq]
  refine tsum_congr fun pq ↦ ?_
  rw [Fin.prod_univ_two]
  simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_one, List.getElem_cons_zero,
    List.getElem_cons_succ, Equiv.symm_trans_apply, lexFinTwoEquiv, one_div_mul_one_div]
  rfl

end MultipleEisensteinDef

/-! ### Section 3: Horizontal Row Bounds and Arbitrary-Depth Absolute Summability -/

section Convergence

private lemma two_mul_sq_add_sq_ge_add_sq (a b : ℝ) :
    (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

private lemma norm_eisLattice_ge_add (τ : ℍ) (m : ℕ) (n : ℤ) :
    ((m + 1 : ℝ) * τ.im + |((m + 1 : ℝ) * τ.re + (n : ℝ))|) / Real.sqrt 2 ≤
      ‖eisLattice τ ((m + 1 : ℤ), n)‖ := by
  have hsq : (((m + 1 : ℝ) * τ.im + |((m + 1 : ℝ) * τ.re + (n : ℝ))|) / Real.sqrt 2) ^ 2 ≤
      ‖eisLattice τ ((m + 1 : ℤ), n)‖ ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num), div_le_iff₀ (by norm_num)]
    have hnormSq : ‖eisLattice τ ((m + 1 : ℤ), n)‖ ^ 2 =
        ((m + 1 : ℝ) * τ.im) ^ 2 + ((m + 1 : ℝ) * τ.re + (n : ℝ)) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, eisLattice_apply]
      have hre : (((m + 1 : ℤ) : ℂ) * (τ : ℂ) + (n : ℂ)).re =
          (m + 1 : ℝ) * τ.re + (n : ℝ) := by simp
      have him : (((m + 1 : ℤ) : ℂ) * (τ : ℂ) + (n : ℂ)).im = (m + 1 : ℝ) * τ.im := by simp
      rw [hre, him, sq, sq]
      ring
    rw [hnormSq, ← sq_abs ((m + 1 : ℝ) * τ.re + (n : ℝ))]
    exact (two_mul_sq_add_sq_ge_add_sq _ _).trans_eq (by ring)
  exact abs_le_of_sq_le_sq' hsq (norm_nonneg _) |>.2

private lemma summable_shift_row (y : ℝ) (hy : 0 < y) {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun j : ℕ ↦ 1 / (y + (j : ℝ)) ^ k) := by
  let c : ℝ := min y 1
  have hsum_nat : Summable (fun j : ℕ ↦ (1 / c ^ k) * ((j + 1 : ℝ) ^ k)⁻¹) :=
    (((Real.summable_nat_pow_inv.mpr (by omega : 1 < k)).comp_injective
      Nat.succ_injective).congr fun j ↦ by simp).mul_left (1 / c ^ k)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_) hsum_nat
  have hj : c * ((j : ℝ) + 1) ≤ y + (j : ℝ) := by
    have hcy : c ≤ y := min_le_left y 1
    have hc1 : c ≤ 1 := min_le_right y 1
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hpow : (c * ((j : ℝ) + 1)) ^ k ≤ (y + (j : ℝ)) ^ k :=
    pow_le_pow_left₀ (by positivity) hj k
  have hle : 1 / (y + (j : ℝ)) ^ k ≤ 1 / (c * ((j : ℝ) + 1)) ^ k :=
    one_div_le_one_div_of_le (by positivity) hpow
  refine hle.trans_eq ?_
  rw [mul_pow, one_div, one_div, mul_inv, mul_comm (c ^ k)⁻¹]

private lemma summable_row_inv_norm_pow (τ : ℍ) (m : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun n : ℤ ↦ 1 / ‖eisLattice τ ((m + 1 : ℤ), n)‖ ^ k) := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hb :=
    (EisensteinSeries.linear_inv_isBigO_right (m + 1 : ℤ) (τ : ℂ)).norm_left.norm_right.pow k
  have hsum : Summable (fun n : ℤ ↦ (|(n : ℝ)| ^ (k : ℝ))⁻¹) :=
    (Real.summable_abs_int_rpow hk').congr fun b ↦ Real.rpow_neg (abs_nonneg _) k
  have hO : (fun n : ℤ ↦ 1 / ‖eisLattice τ ((m + 1 : ℤ), n)‖ ^ k) =O[cofinite]
      fun n : ℤ ↦ (|(n : ℝ)| ^ (k : ℝ))⁻¹ := by
    refine hb.congr' (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
    · simp [eisLattice_apply, one_div, inv_pow]
    · simp [Real.rpow_natCast]
  exact summable_of_isBigO hsum hO

private lemma mul_shift_row_term (y : ℝ) (m k q : ℕ) (hk : 1 ≤ k) :
    (m + 1 : ℝ) * (1 / ((m + 1 : ℝ) * (y + (q : ℝ))) ^ k) =
      (1 / (m + 1 : ℝ) ^ (k - 1)) * (1 / (y + (q : ℝ)) ^ k) := by
  have hp : (m + 1 : ℝ) ^ k = (m + 1 : ℝ) ^ (k - 1) * (m + 1 : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [mul_pow, hp]
  field_simp

private lemma tsum_shift_row_le (y : ℝ) (hy : 0 < y) (m : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (∑' j : ℕ, 1 / ((m + 1 : ℝ) * y + (j : ℝ)) ^ k) ≤
      (1 / ((m + 1 : ℝ) ^ (k - 1))) * ∑' q : ℕ, 1 / (y + (q : ℝ)) ^ k := by
  let e : ℕ × Fin (m + 1) ≃ ℕ :=
    { toFun qr := qr.1 * (m + 1) + qr.2.val
      invFun j := (j / (m + 1), ⟨j % (m + 1), Nat.mod_lt j (Nat.succ_pos m)⟩)
      left_inv qr := by
        ext1
        · dsimp only
          rw [mul_comm qr.1 (m + 1), Nat.mul_add_div (Nat.succ_pos m),
            Nat.div_eq_of_lt qr.2.isLt, add_zero]
        · ext; simp [Nat.add_mod, qr.2.isLt, Nat.mod_eq_of_lt]
      right_inv j := by
        dsimp only
        rw [Nat.div_add_mod' j (m + 1)] }
  have hsum_q := summable_shift_row y hy hk
  have hsum_prod : Summable (fun qr : ℕ × Fin (m + 1) ↦
      1 / ((m + 1 : ℝ) * (y + (qr.1 : ℝ))) ^ k) := by
    rw [summable_prod_of_nonneg (fun _ ↦ by positivity)]
    refine ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (hsum_q.mul_left (1 / (m + 1 : ℝ) ^ (k - 1))).congr fun q ↦ ?_
    rw [← mul_shift_row_term y m k q (by omega)]
    push_cast
    rfl
  have hsum_lhs : Summable (fun j : ℕ ↦ 1 / ((m + 1 : ℝ) * y + (j : ℝ)) ^ k) :=
    summable_shift_row ((m + 1 : ℝ) * y) (mul_pos (by positivity) hy) hk
  rw [← e.tsum_eq]
  have hle : (∑' qr : ℕ × Fin (m + 1), 1 / ((m + 1 : ℝ) * y + (e qr : ℝ)) ^ k) ≤
      ∑' qr : ℕ × Fin (m + 1), 1 / ((m + 1 : ℝ) * (y + (qr.1 : ℝ))) ^ k := by
    refine (e.summable_iff.mpr hsum_lhs).tsum_le_tsum (fun qr ↦ ?_) hsum_prod
    refine one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) ?_ k)
    have heval : (e qr : ℝ) = (qr.1 : ℝ) * (m + 1 : ℝ) + (qr.2.val : ℝ) := by
      simp only [e, Equiv.coe_fn_mk, Nat.cast_add, Nat.cast_mul, Nat.cast_add_one]
    rw [heval, mul_add]
    linarith [Nat.cast_nonneg (α := ℝ) qr.2.val]
  refine hle.trans_eq ?_
  rw [hsum_prod.tsum_prod]
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← tsum_mul_left]
  refine tsum_congr fun q ↦ ?_
  push_cast
  exact mul_shift_row_term y m k q (by omega)

private lemma tsum_row_inv_norm_pow_le (τ : ℍ) (m : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (∑' n : ℤ, 1 / ‖eisLattice τ ((m + 1 : ℤ), n)‖ ^ k) ≤
      (2 * (Real.sqrt 2) ^ k * ∑' q : ℕ, 1 / (τ.im + (q : ℝ)) ^ k) /
        ((m + 1 : ℝ) ^ (k - 1)) := by
  let n0 : ℤ := ⌊-((m + 1 : ℝ) * τ.re)⌋
  let eSplit : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun
        | .inl j => n0 + (j + 1 : ℤ)
        | .inr j => n0 - (j : ℤ)
      invFun n :=
        if h : n0 < n then .inl (n - n0 - 1).toNat else .inr (n0 - n).toNat
      left_inv x := by
        cases x with
        | inl j =>
          have hlt : n0 < n0 + (j + 1 : ℤ) := by omega
          simp [hlt]
        | inr j =>
          have hnlt : ¬ n0 < n0 - (j : ℤ) := by omega
          simp [hnlt]
      right_inv n := by
        by_cases h : n0 < n
        · simp [h]
        · simp [h]; omega }
  have hrow := summable_row_inv_norm_pow τ m hk
  have hshift := summable_shift_row ((m + 1 : ℝ) * τ.im) (mul_pos (by positivity) τ.im_pos) hk
  have hsum_inl : Summable (fun j : ℕ ↦
      1 / ‖eisLattice τ ((m + 1 : ℤ), n0 + (j + 1 : ℤ))‖ ^ k) :=
    hrow.comp_injective fun _ _ hab ↦ by omega
  have hsum_inr : Summable (fun j : ℕ ↦
      1 / ‖eisLattice τ ((m + 1 : ℤ), n0 - (j : ℤ))‖ ^ k) :=
    hrow.comp_injective fun _ _ hab ↦ by omega
  rw [← eSplit.tsum_eq, hsum_inl.tsum_sum hsum_inr]
  have hinl_le : (∑' j : ℕ, 1 / ‖eisLattice τ ((m + 1 : ℤ), n0 + (j + 1 : ℤ))‖ ^ k) ≤
      (Real.sqrt 2) ^ k * ∑' j : ℕ, 1 / ((m + 1 : ℝ) * τ.im + (j : ℝ)) ^ k := by
    rw [← tsum_mul_left]
    refine hsum_inl.tsum_le_tsum (fun j ↦ ?_) (hshift.mul_left _)
    have hgt : -1 < (n0 : ℝ) + ((m + 1 : ℝ) * τ.re) := by
      have h1 : -((m + 1 : ℝ) * τ.re) - 1 < (n0 : ℝ) := Int.sub_one_lt_floor _
      linarith
    have habs : (j : ℝ) ≤ |((m + 1 : ℝ) * τ.re + ((n0 + (j + 1 : ℤ) : ℤ) : ℝ))| := by
      push_cast
      have hpos : (j : ℝ) ≤ (m + 1 : ℝ) * τ.re + ((n0 : ℝ) + ((j : ℝ) + 1)) := by linarith
      exact hpos.trans (le_abs_self _)
    have hbd : ((m + 1 : ℝ) * τ.im + (j : ℝ)) / Real.sqrt 2 ≤
        ‖eisLattice τ ((m + 1 : ℤ), n0 + (j + 1 : ℤ))‖ := by
      refine le_trans (div_le_div_of_nonneg_right (add_le_add_right habs _) (by positivity)) ?_
      exact norm_eisLattice_ge_add τ m (n0 + (j + 1 : ℤ))
    have hpow : (((m + 1 : ℝ) * τ.im + (j : ℝ)) ^ k) / (Real.sqrt 2) ^ k ≤
        ‖eisLattice τ ((m + 1 : ℤ), n0 + (j + 1 : ℤ))‖ ^ k := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (by positivity) hbd k
    have hle1 := one_div_le_one_div_of_le (by positivity) hpow
    simpa [div_eq_mul_inv, one_div] using hle1
  have hinr_le : (∑' j : ℕ, 1 / ‖eisLattice τ ((m + 1 : ℤ), n0 - (j : ℤ))‖ ^ k) ≤
      (Real.sqrt 2) ^ k * ∑' j : ℕ, 1 / ((m + 1 : ℝ) * τ.im + (j : ℝ)) ^ k := by
    rw [← tsum_mul_left]
    refine hsum_inr.tsum_le_tsum (fun j ↦ ?_) (hshift.mul_left _)
    have hfloor : (n0 : ℝ) + ((m + 1 : ℝ) * τ.re) ≤ 0 := by
      have h1 : (n0 : ℝ) ≤ -((m + 1 : ℝ) * τ.re) := Int.floor_le _
      linarith
    have habs : (j : ℝ) ≤ |((m + 1 : ℝ) * τ.re + ((n0 - (j : ℤ) : ℤ) : ℝ))| := by
      push_cast
      have hpos : (j : ℝ) ≤ -((m + 1 : ℝ) * τ.re + ((n0 : ℝ) - (j : ℝ))) := by linarith
      exact hpos.trans (neg_le_abs _)
    have hbd : ((m + 1 : ℝ) * τ.im + (j : ℝ)) / Real.sqrt 2 ≤
        ‖eisLattice τ ((m + 1 : ℤ), n0 - (j : ℤ))‖ := by
      refine le_trans (div_le_div_of_nonneg_right (add_le_add_right habs _) (by positivity)) ?_
      exact norm_eisLattice_ge_add τ m (n0 - (j : ℤ))
    have hpow : (((m + 1 : ℝ) * τ.im + (j : ℝ)) ^ k) / (Real.sqrt 2) ^ k ≤
        ‖eisLattice τ ((m + 1 : ℤ), n0 - (j : ℤ))‖ ^ k := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (by positivity) hbd k
    have hle1 := one_div_le_one_div_of_le (by positivity) hpow
    simpa [div_eq_mul_inv, one_div] using hle1
  have hsum2 := add_le_add hinl_le hinr_le
  have hmain := tsum_shift_row_le τ.im τ.im_pos m hk
  calc
    _ ≤ (Real.sqrt 2) ^ k * (∑' j : ℕ, 1 / ((m + 1 : ℝ) * τ.im + (j : ℝ)) ^ k) +
        (Real.sqrt 2) ^ k * (∑' j : ℕ, 1 / ((m + 1 : ℝ) * τ.im + (j : ℝ)) ^ k) := hsum2
    _ = 2 * (Real.sqrt 2) ^ k * ∑' j : ℕ, 1 / ((m + 1 : ℝ) * τ.im + (j : ℝ)) ^ k := by ring
    _ ≤ 2 * (Real.sqrt 2) ^ k *
        ((1 / (m + 1 : ℝ) ^ (k - 1)) * ∑' q : ℕ, 1 / (τ.im + (q : ℝ)) ^ k) :=
      mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = _ := by ring

private def finSuccEquiv (α : Type*) (s : ℕ) : α × (Fin s → α) ≃ (Fin (s + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun g := (g 0, Fin.tail g)
  left_inv p := Prod.ext rfl (funext fun i ↦ by simp)
  right_inv g := funext fun i ↦ Fin.cases rfl (fun j ↦ rfl) i

private lemma prod_finSuccEquiv {α : Type*} (f : ℕ → α → ℝ) (s : ℕ) (p : α × (Fin s → α)) :
    (∏ i : Fin (s + 1), f i.val (finSuccEquiv α s p i)) =
      f 0 p.1 * ∏ j : Fin s, f (j.val + 1) (p.2 j) := by
  rw [Fin.prod_univ_succ]
  simp [finSuccEquiv]

private lemma summable_fin_prod {α : Type*} (f : ℕ → α → ℝ) (hf_nn : ∀ i a, 0 ≤ f i a)
    (hf : ∀ i, Summable (f i)) :
    ∀ s : ℕ, Summable (fun g : Fin s → α ↦ ∏ i : Fin s, f i.val (g i))
  | 0 => (hasSum_fintype _).summable
  | s + 1 => by
    have ih := summable_fin_prod (fun i a ↦ f (i + 1) a) (fun i a ↦ hf_nn (i + 1) a)
      (fun i ↦ hf (i + 1)) s
    have hprod : Summable (fun p : α × (Fin s → α) ↦
        f 0 p.1 * ∏ j : Fin s, f (j.val + 1) (p.2 j)) := by
      rw [summable_prod_of_nonneg (fun _ ↦ mul_nonneg (hf_nn _ _)
        (Finset.prod_nonneg fun _ _ ↦ hf_nn _ _))]
      refine ⟨fun a ↦ ih.mul_left (f 0 a), ?_⟩
      simp_rw [tsum_mul_left]
      exact (hf 0).mul_right _
    exact (finSuccEquiv α s).summable_iff.mp
      (hprod.congr fun p ↦ (prod_finSuccEquiv f s p).symm)

private lemma tsum_fin_prod_le {α : Type*} (f : ℕ → α → ℝ) (hf_nn : ∀ i a, 0 ≤ f i a)
    (hf : ∀ i, Summable (f i)) (C : ℕ → ℝ) (hC : ∀ i, ∑' a, f i a ≤ C i) :
    ∀ s : ℕ, (∑' g : Fin s → α, ∏ i : Fin s, f i.val (g i)) ≤ ∏ i : Fin s, C i.val
  | 0 => by simp
  | s + 1 => by
    have ih := tsum_fin_prod_le (fun i a ↦ f (i + 1) a) (fun i a ↦ hf_nn (i + 1) a)
      (fun i ↦ hf (i + 1)) (fun i ↦ C (i + 1)) (fun i ↦ hC (i + 1)) s
    have hrest := summable_fin_prod (fun i a ↦ f (i + 1) a) (fun i a ↦ hf_nn (i + 1) a)
      (fun i ↦ hf (i + 1)) s
    have hprod_sum : Summable (fun p : α × (Fin s → α) ↦
        f 0 p.1 * ∏ j : Fin s, f (j.val + 1) (p.2 j)) := by
      rw [summable_prod_of_nonneg (fun _ ↦ mul_nonneg (hf_nn _ _)
        (Finset.prod_nonneg fun _ _ ↦ hf_nn _ _))]
      refine ⟨fun a ↦ hrest.mul_left (f 0 a), ?_⟩
      simp_rw [tsum_mul_left]
      exact (hf 0).mul_right _
    have htsum_eq : (∑' g : Fin (s + 1) → α, ∏ i : Fin (s + 1), f i.val (g i)) =
        ∑' p : α × (Fin s → α), f 0 p.1 * ∏ j : Fin s, f (j.val + 1) (p.2 j) := by
      rw [← (finSuccEquiv α s).tsum_eq (fun g ↦ ∏ i : Fin (s + 1), f i.val (g i))]
      exact tsum_congr fun p ↦ prod_finSuccEquiv f s p
    rw [htsum_eq, hprod_sum.tsum_prod]
    simp_rw [tsum_mul_left, tsum_mul_right, Fin.prod_univ_succ]
    exact mul_le_mul (hC 0) ih (tsum_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ hf_nn _ _)
      (le_trans (tsum_nonneg (hf_nn 0)) (hC 0))

private lemma summable_upper_slice (k : List ℕ) (hhead : ∀ hne : k ≠ [], 3 ≤ k.head hne)
    (htail : ∀ c ∈ k.tail, 2 ≤ c) (s : ℕ) (hs : s ≤ k.length) (hs_pos : 1 ≤ s) (τ : ℍ) :
    Summable (fun mn : {m : Fin s → ℕ // Antitone m} × (Fin s → ℤ) ↦
      ∏ i : Fin s, 1 / ‖eisLattice τ ((mn.1.val i + 1 : ℤ), mn.2 i)‖ ^ k[i.val]) := by
  have hk_ge2 : ∀ i : Fin s, 2 ≤ k[i.val] := by
    intro i
    by_cases hi0 : i.val = 0
    · have hne : k ≠ [] := by intro h0; simp [h0] at hs; omega
      have h0 : k[0] = k.head hne := (List.head_eq_getElem_zero hne).symm
      simpa [hi0, h0] using le_trans (by decide : 2 ≤ 3) (hhead hne)
    · have hi_mem : k[i.val] ∈ k.tail := by
        cases k with
        | nil => simp at hs; omega
        | cons a t =>
          have hi_lt : i.val - 1 < t.length := by simp at hs; omega
          have hget : (a :: t)[i.val] = t[i.val - 1] := by
            obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi0
            simp [hj]
          rw [hget]
          exact List.getElem_mem hi_lt
      exact htail _ hi_mem
  let C : ℕ → ℝ := fun i ↦ if hi : i < s then
    2 * (Real.sqrt 2) ^ k[i] * ∑' q : ℕ, 1 / (τ.im + (q : ℝ)) ^ k[i] else 0
  rw [summable_prod_of_nonneg (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)]
  refine ⟨fun m ↦ summable_fin_prod (fun i n ↦ if hi : i < s then
      1 / ‖eisLattice τ ((m.val ⟨i, hi⟩ + 1 : ℤ), n)‖ ^ k[i] else 0)
    (fun i n ↦ by split_ifs <;> positivity)
    (fun i ↦ by
      by_cases hi : i < s
      · simp only [dite_eq_left hi]
        exact summable_row_inv_norm_pow τ (m.val ⟨i, hi⟩) (hk_ge2 ⟨i, hi⟩)
      · simp [dite_eq_right hi]) s |>.congr (fun n ↦ Finset.prod_congr rfl fun i _ ↦ by
      simp [i.isLt]), ?_⟩
  have hbd : ∀ m : {m : Fin s → ℕ // Antitone m},
      (∑' n : Fin s → ℤ,
        ∏ i : Fin s, 1 / ‖eisLattice τ ((m.val i + 1 : ℤ), n i)‖ ^ k[i.val]) ≤
        (∏ i : Fin s, C i.val) *
          ∏ i : Fin s, 1 / ((m.val i + 1 : ℝ) ^ (k[i.val] - 1)) := by
    intro m
    let f : ℕ → ℤ → ℝ := fun i n ↦ if hi : i < s then
      1 / ‖eisLattice τ ((m.val ⟨i, hi⟩ + 1 : ℤ), n)‖ ^ k[i] else 0
    have heq_f : (fun n : Fin s → ℤ ↦
        ∏ i : Fin s, 1 / ‖eisLattice τ ((m.val i + 1 : ℤ), n i)‖ ^ k[i.val]) =
        fun n ↦ ∏ i : Fin s, f i.val (n i) := by
      ext n; refine Finset.prod_congr rfl fun i _ ↦ by simp [f, i.isLt]
    rw [heq_f]
    have hle := tsum_fin_prod_le f (fun i n ↦ by dsimp [f]; split_ifs <;> positivity)
      (fun i ↦ by
        dsimp [f]; split_ifs with hi
        · exact summable_row_inv_norm_pow τ (m.val ⟨i, hi⟩) (hk_ge2 ⟨i, hi⟩)
        · exact summable_zero)
      (fun i ↦ if hi : i < s then C i / ((m.val ⟨i, hi⟩ + 1 : ℝ) ^ (k[i] - 1)) else 0)
      (fun i ↦ by
        dsimp [f, C]
        split_ifs with hi
        · exact tsum_row_inv_norm_pow_le τ (m.val ⟨i, hi⟩) (hk_ge2 ⟨i, hi⟩)
        · simp) s
    refine hle.trans_eq ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [i.isLt, div_eq_mul_inv]
  have htake_pos : ∀ c ∈ (k.take s).map (· - 1), 1 ≤ c := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_take] at hi
    have hi_s : i < s := lt_of_lt_of_le hi (Nat.min_le_left s k.length)
    have hx2 : 2 ≤ k[i] := hk_ge2 ⟨i, hi_s⟩
    rw [List.getElem_take]
    omega
  have htake_head : ∀ hne : (k.take s).map (· - 1) ≠ [],
      2 ≤ ((k.take s).map (· - 1)).head hne := by
    intro hne
    have hne_k : k ≠ [] := fun h0 ↦ by simp [h0] at hne
    rw [List.head_map, List.head_take]
    have hk3 := hhead hne_k
    omega
  have hzeta_sum := MultipleZeta.summable_multipleZetaStar htake_pos htake_head
  have hlen : ((k.take s).map (· - 1)).length = s := by simp [hs]
  let eFin : Fin ((k.take s).map (· - 1)).length ≃ Fin s := finCongr hlen
  let eAnt : {m : Fin ((k.take s).map (· - 1)).length → ℕ // Antitone m} ≃
      {m : Fin s → ℕ // Antitone m} :=
    { toFun m := ⟨fun i ↦ m.val (eFin.symm i), fun _ _ hij ↦ m.property hij⟩
      invFun m := ⟨fun i ↦ m.val (eFin i), fun _ _ hij ↦ m.property hij⟩
      left_inv m := Subtype.ext (funext fun i ↦ by simp [eFin])
      right_inv m := Subtype.ext (funext fun i ↦ by simp [eFin]) }
  have hzeta_s : Summable (fun m : {m : Fin s → ℕ // Antitone m} ↦
      ∏ i : Fin s, 1 / ((m.val i + 1 : ℝ) ^ (k[i.val] - 1))) := by
    refine (eAnt.symm.summable_iff.mpr hzeta_sum).congr fun m ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← Fintype.prod_equiv eFin.symm]
    intro i
    simp [eAnt, eFin, List.getElem_take]
  refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦
    Finset.prod_nonneg fun _ _ ↦ by positivity) hbd
    (hzeta_s.mul_left (∏ i : Fin s, C i.val))

private lemma summable_lower_slice (k : List ℕ) (hhead : ∀ hne : k ≠ [], 3 ≤ k.head hne)
    (htail : ∀ c ∈ k.tail, 2 ≤ c) (s : ℕ) (hs : s ≤ k.length) (τ : ℍ) :
    Summable (fun n : {n : Fin (k.length - s) → ℕ // StrictAnti n} ↦
      ∏ j : Fin (k.length - s), 1 / ‖eisLattice τ (0, (n.val j + 1 : ℤ))‖ ^ k[s + j.val]) := by
  have hdrop_pos : ∀ c ∈ k.drop s, 1 ≤ c := by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    have hlt : s + j < k.length := by rw [List.length_drop] at hj; omega
    rw [List.getElem_drop]
    by_cases hs0 : s = 0
    · by_cases hj0 : j = 0
      · have hne : k ≠ [] := fun h0 ↦ by simp [h0] at hlt
        have h0 : k[0] = k.head hne := (List.head_eq_getElem_zero hne).symm
        have hge3 := hhead hne
        simp only [hs0, hj0, add_zero, h0]
        omega
      · have hmem : k[s + j] ∈ k.tail := by
          cases k with
          | nil => simp at hlt
          | cons a t =>
            obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
            simp only [hs0, zero_add, hj', List.getElem_cons_succ, List.tail_cons]
            exact List.getElem_mem
              (by simp only [hs0, zero_add, hj', List.length_cons] at hlt; omega)
        exact le_trans (by decide : 1 ≤ 2) (htail _ hmem)
    · have hmem : k[s + j] ∈ k.tail := by
        cases k with
        | nil => simp at hlt
        | cons a t =>
          have hpos : s + j ≠ 0 := by omega
          obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hpos
          simp only [hj', List.getElem_cons_succ, List.tail_cons]
          exact List.getElem_mem (by simp only [hj', List.length_cons] at hlt; omega)
      exact le_trans (by decide : 1 ≤ 2) (htail _ hmem)
  have hdrop_head : ∀ hne : k.drop s ≠ [], 2 ≤ (k.drop s).head hne := by
    intro hne
    have hs_lt : s < k.length := by
      have hlen_pos : 0 < (k.drop s).length := List.length_pos_of_ne_nil hne
      rw [List.length_drop] at hlen_pos
      omega
    rw [List.head_eq_getElem_zero hne]
    simp only [List.getElem_drop, Nat.add_zero]
    by_cases hs0 : s = 0
    · have hne_k : k ≠ [] := fun h0 ↦ by simp [h0] at hs_lt
      have h0 : k[0] = k.head hne_k := (List.head_eq_getElem_zero hne_k).symm
      have hge3 := hhead hne_k
      simp only [hs0, h0]
      omega
    · have hmem : k[s] ∈ k.tail := by
        cases k with
        | nil => simp at hs_lt
        | cons a t =>
          obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs0
          simp only [List.getElem_cons_succ, List.tail_cons]
          exact List.getElem_mem (by simp at hs_lt; omega)
      exact htail _ hmem
  have hzeta := MultipleZeta.summable_multipleZeta hdrop_pos hdrop_head
  have hlen : (k.drop s).length = k.length - s := List.length_drop
  let eFin : Fin (k.drop s).length ≃ Fin (k.length - s) := finCongr hlen
  let eAnti : {n : Fin (k.drop s).length → ℕ // StrictAnti n} ≃
      {n : Fin (k.length - s) → ℕ // StrictAnti n} :=
    { toFun n := ⟨fun j ↦ n.val (eFin.symm j), fun _ _ hij ↦ n.property hij⟩
      invFun n := ⟨fun j ↦ n.val (eFin j), fun _ _ hij ↦ n.property hij⟩
      left_inv n := Subtype.ext (funext fun j ↦ by simp [eFin])
      right_inv n := Subtype.ext (funext fun j ↦ by simp [eFin]) }
  refine (eAnti.symm.summable_iff.mpr hzeta).congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  refine Fintype.prod_equiv eFin _ _ fun j ↦ ?_
  have heq : ‖eisLattice τ (0, (n.val (Fin.cast hlen j) + 1 : ℤ))‖ =
      (n.val (Fin.cast hlen j) + 1 : ℝ) := by
    simp [eisLattice_apply]
    norm_cast
  simp only [eAnti, eFin, Equiv.coe_fn_symm_mk, Fin.getElem_fin,
    List.getElem_drop, finCongr_apply, Fin.val_cast, heq, one_div]

private abbrev EisSlice (r s : ℕ) : Type :=
  ({m : Fin s → ℕ // Antitone m} × (Fin s → ℤ)) × {n : Fin (r - s) → ℕ // StrictAnti n}

private def eisSliceZeroEquiv (r : ℕ) :
    EisSlice r 0 ≃ {n : Fin (r - 0) → ℕ // StrictAnti n} where
  toFun x := x.2
  invFun n := ((⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩, fun i ↦ i.elim0), n)
  left_inv x := by
    ext i
    · exact i.elim0
    · exact i.elim0
    · rfl
  right_inv _ := rfl

private lemma eisSlice_sigma_upper_eq {r : ℕ} {s₁ s₂ : Fin (r + 1)}
    {x₁ : EisSlice r s₁.val} {x₂ : EisSlice r s₂.val}
    (heq : (⟨s₁, x₁⟩ : Σ s : Fin (r + 1), EisSlice r s.val) = ⟨s₂, x₂⟩)
    {i : ℕ} (hi₁ : i < s₁.val) (hi₂ : i < s₂.val) :
    x₁.1.1.val ⟨i, hi₁⟩ = x₂.1.1.val ⟨i, hi₂⟩ ∧ x₁.1.2 ⟨i, hi₁⟩ = x₂.1.2 ⟨i, hi₂⟩ := by
  cases heq
  exact ⟨rfl, rfl⟩

private lemma eisSlice_sigma_lower_eq {r : ℕ} {s₁ s₂ : Fin (r + 1)}
    {x₁ : EisSlice r s₁.val} {x₂ : EisSlice r s₂.val}
    (heq : (⟨s₁, x₁⟩ : Σ s : Fin (r + 1), EisSlice r s.val) = ⟨s₂, x₂⟩)
    {j : ℕ} (hj₁ : j < r - s₁.val) (hj₂ : j < r - s₂.val) :
    x₁.2.val ⟨j, hj₁⟩ = x₂.2.val ⟨j, hj₂⟩ := by
  cases heq
  rfl

private lemma summable_prod_mul_of_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf_nn : ∀ a, 0 ≤ f a) (hg_nn : ∀ b, 0 ≤ g b) (hf : Summable f) (hg : Summable g) :
    Summable (fun p : α × β ↦ f p.1 * g p.2) := by
  rw [summable_prod_of_nonneg (fun p ↦ mul_nonneg (hf_nn p.1) (hg_nn p.2))]
  refine ⟨fun a ↦ hg.mul_left (f a), ?_⟩
  simpa only [tsum_mul_left] using hf.mul_right (∑' b, g b)

private lemma summable_eis_slice (k : List ℕ) (hhead : ∀ hne : k ≠ [], 3 ≤ k.head hne)
    (htail : ∀ c ∈ k.tail, 2 ≤ c) (s : Fin (k.length + 1)) (τ : ℍ) :
    Summable (fun x : EisSlice k.length s.val ↦
      (∏ i : Fin s.val, 1 / ‖eisLattice τ ((x.1.1.val i + 1 : ℤ), x.1.2 i)‖ ^ k[i.val]) *
      (∏ j : Fin (k.length - s.val),
        1 / ‖eisLattice τ (0, (x.2.val j + 1 : ℤ))‖ ^ k[s.val + j.val])) := by
  have hlow := summable_lower_slice k hhead htail s.val (Nat.lt_succ_iff.mp s.isLt) τ
  rcases Nat.eq_zero_or_pos s.val with hs0 | hs_pos
  · rcases s with ⟨s_val, hs_lt⟩
    dsimp only at hs0
    subst hs0
    have hlow0 : Summable (fun x : EisSlice k.length 0 ↦
        ∏ j : Fin (k.length - 0), 1 / ‖eisLattice τ (0, (x.2.val j + 1 : ℤ))‖ ^ k[0 + j.val]) :=
      (eisSliceZeroEquiv k.length).summable_iff.mpr hlow
    refine hlow0.congr fun x ↦ ?_
    have h1 : (∏ i : Fin 0, 1 / ‖eisLattice τ ((x.1.1.val i + 1 : ℤ), x.1.2 i)‖ ^ k[i.val]) = 1 :=
      Finset.prod_eq_one fun i _ ↦ i.elim0
    rw [h1, one_mul]
  · have hup := summable_upper_slice k hhead htail s.val (Nat.lt_succ_iff.mp s.isLt) hs_pos τ
    exact summable_prod_mul_of_nonneg
      (f := fun mn : {m : Fin s.val → ℕ // Antitone m} × (Fin s.val → ℤ) ↦
        ∏ i : Fin s.val, 1 / ‖eisLattice τ ((mn.1.val i + 1 : ℤ), mn.2 i)‖ ^ k[i.val])
      (g := fun n : {n : Fin (k.length - s.val) → ℕ // StrictAnti n} ↦
        ∏ j : Fin (k.length - s.val), 1 / ‖eisLattice τ (0, (n.val j + 1 : ℤ))‖ ^ k[s.val + j.val])
      (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
      (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity) hup hlow

/-- Unconditional absolute summability of multiple Eisenstein series of arbitrary depth $r \ge 0$
whenever $k_1 \ge 3$ and $k_2, \dots, k_r \ge 2$. -/
theorem summable_norm_multipleEisensteinSeries {k : List ℕ}
    (hhead : ∀ hne : k ≠ [], 3 ≤ k.head hne) (htail : ∀ c ∈ k.tail, 2 ≤ c) (τ : ℍ) :
    Summable (fun p : {p : Fin k.length → ℤ × ℤ //
      (∀ ⦃i j : Fin k.length⦄, i < j →
        latticeGt (eisLattice τ (p i)) (eisLattice τ (p j))) ∧
        ∀ i : Fin k.length, isPosCone (eisLattice τ (p i))} ↦
      ‖∏ i : Fin k.length, 1 / (eisLattice τ (p.val i)) ^ k[i]‖) := by
  rw [← (eisChainLexEquiv k.length τ).symm.summable_iff]
  let r := k.length
  let splitIdx (p : {p : Fin r → ℤ × ℤ //
      StrictAnti (toLex ∘ p) ∧ ∀ i : Fin r, toLex (0, 0) < toLex (p i)}) : Fin (r + 1) :=
    ⟨(Finset.univ.filter fun i : Fin r ↦ 0 < (p.val i).1).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin r))⟩
  have hSigma_sum : Summable (fun sx : Σ s : Fin (r + 1), EisSlice r s.val ↦
      (∏ i : Fin sx.1.val, 1 / ‖eisLattice τ ((sx.2.1.1.val i + 1 : ℤ), sx.2.1.2 i)‖ ^ k[i.val]) *
      (∏ j : Fin (r - sx.1.val),
        1 / ‖eisLattice τ (0, (sx.2.2.val j + 1 : ℤ))‖ ^ k[sx.1.val + j.val])) := by
    rw [summable_sigma_of_nonneg (fun _ ↦ mul_nonneg
      (Finset.prod_nonneg fun _ _ ↦ by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity))]
    refine ⟨fun s ↦ summable_eis_slice k hhead htail s τ, (hasSum_fintype _).summable⟩
  have hp_fst_nonneg : ∀ (p : {p : Fin r → ℤ × ℤ //
      StrictAnti (toLex ∘ p) ∧ ∀ i : Fin r, toLex (0, 0) < toLex (p i)}) (i : Fin r),
      0 ≤ (p.val i).1 := by
    intro p i
    have hi := Prod.Lex.toLex_lt_toLex.mp (p.property.2 i)
    rcases hi with h | ⟨h0, _⟩ <;> omega
  have hp_fst_anti : ∀ (p : {p : Fin r → ℤ × ℤ //
      StrictAnti (toLex ∘ p) ∧ ∀ i : Fin r, toLex (0, 0) < toLex (p i)}),
      Antitone (fun i ↦ (p.val i).1) := by
    intro p i j hij
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact ((Prod.Lex.toLex_lt_toLex'.mp (p.property.1 hlt)).1)
  have hp_pos_iff : ∀ (p : {p : Fin r → ℤ × ℤ //
      StrictAnti (toLex ∘ p) ∧ ∀ i : Fin r, toLex (0, 0) < toLex (p i)}) (i : Fin r),
      0 < (p.val i).1 ↔ i.val < (splitIdx p).val := by
    intro p i
    have hsub : Finset.univ.filter (fun j : Fin r ↦ 0 < (p.val j).1) =
        Finset.univ.filter (fun j : Fin r ↦ j.val < (splitIdx p).val) →
        (0 < (p.val i).1 ↔ i.val < (splitIdx p).val) := by
      intro hset
      have := Finset.ext_iff.mp hset i
      simpa using this
    apply hsub
    have hdown : ∀ j k : Fin r, j ≤ k → 0 < (p.val k).1 → 0 < (p.val j).1 :=
      fun j k hjk hk ↦ lt_of_lt_of_le hk (hp_fst_anti p hjk)
    let F := Finset.univ.filter (fun j : Fin r ↦ 0 < (p.val j).1)
    have hF_eq : F.card = (splitIdx p).val := rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj
      have hsubIic : Finset.Iic j ⊆ F := fun a ha ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, hdown a j (Finset.mem_Iic.mp ha) hj⟩
      have hcard := Finset.card_le_card hsubIic
      rw [Fin.card_Iic, hF_eq] at hcard
      omega
    · intro hj
      by_contra hnot
      have hsubIio : F ⊆ Finset.Iio j := by
        intro a ha
        rw [Finset.mem_Iio]
        by_contra hge
        exact hnot (hdown j a (not_lt.mp hge) (Finset.mem_filter.mp ha).2)
      have hcard := Finset.card_le_card hsubIio
      rw [Fin.card_Iio, hF_eq] at hcard
      omega
  let embed (p : {p : Fin r → ℤ × ℤ //
      StrictAnti (toLex ∘ p) ∧ ∀ i : Fin r, toLex (0, 0) < toLex (p i)}) :
      Σ s : Fin (r + 1), EisSlice r s.val :=
    ⟨splitIdx p,
      ((⟨fun i ↦ ((p.val ⟨i.val, lt_of_lt_of_le i.isLt (Nat.lt_succ_iff.mp
          (splitIdx p).isLt)⟩).1 - 1).toNat,
          fun i j hij ↦ by
            have hij' : (⟨i.val, lt_of_lt_of_le i.isLt (Nat.lt_succ_iff.mp
                (splitIdx p).isLt)⟩ : Fin r) ≤
                ⟨j.val, lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp (splitIdx p).isLt)⟩ :=
              Fin.mk_le_mk.mpr hij
            have ha := hp_fst_anti p hij'
            dsimp only at ha ⊢
            omega⟩,
        fun i ↦ (p.val ⟨i.val, lt_of_lt_of_le i.isLt (Nat.lt_succ_iff.mp (splitIdx p).isLt)⟩).2),
      ⟨fun j ↦ ((p.val ⟨(splitIdx p).val + j.val, by omega⟩).2 - 1).toNat,
        fun a b hab ↦ by
          have ha_lt : (splitIdx p).val + a.val < r := by omega
          have hb_lt : (splitIdx p).val + b.val < r := by omega
          let ia : Fin r := ⟨(splitIdx p).val + a.val, ha_lt⟩
          let ib : Fin r := ⟨(splitIdx p).val + b.val, hb_lt⟩
          have ha0 : (p.val ia).1 = 0 := by
            have h1 := hp_fst_nonneg p ia
            have hnot : ¬ ia.val < (splitIdx p).val := by dsimp [ia]; omega
            have h2 := mt (hp_pos_iff p ia).mp hnot
            omega
          have hb0 : (p.val ib).1 = 0 := by
            have h1 := hp_fst_nonneg p ib
            have hnot : ¬ ib.val < (splitIdx p).val := by dsimp [ib]; omega
            have h2 := mt (hp_pos_iff p ib).mp hnot
            omega
          have ha_pos : 0 < (p.val ia).2 := by
            rcases Prod.Lex.toLex_lt_toLex.mp (p.property.2 ia) with h | ⟨_, h⟩
            · omega
            · exact h
          have hb_pos : 0 < (p.val ib).2 := by
            rcases Prod.Lex.toLex_lt_toLex.mp (p.property.2 ib) with h | ⟨_, h⟩
            · omega
            · exact h
          have hlt := p.property.1 (show ia < ib by change ia.val < ib.val; dsimp [ia, ib]; omega)
          rw [Function.comp_apply, Function.comp_apply, Prod.Lex.toLex_lt_toLex, ha0, hb0] at hlt
          dsimp only
          change ((p.val ib).2 - 1).toNat < ((p.val ia).2 - 1).toNat
          rcases hlt with hfalse | ⟨_, hsnd⟩
          · omega
          · omega⟩)⟩
  have hembed_inj : Function.Injective embed := by
    intro p₁ p₂ heq
    have hs : splitIdx p₁ = splitIdx p₂ := congrArg Sigma.fst heq
    have hs_val : (splitIdx p₁).val = (splitIdx p₂).val := congrArg Fin.val hs
    refine Subtype.ext (funext fun i ↦ ?_)
    by_cases hi : i.val < (splitIdx p₁).val
    · have hi₂ : i.val < (splitIdx p₂).val := hs_val ▸ hi
      have h1 := hp_pos_iff p₁ i |>.mpr hi
      have h2 := hp_pos_iff p₂ i |>.mpr hi₂
      obtain ⟨hm, hn⟩ := eisSlice_sigma_upper_eq heq hi hi₂
      have hm' : ((p₁.val i).1 - 1).toNat = ((p₂.val i).1 - 1).toNat := by
        simpa [embed] using hm
      have hn' : (p₁.val i).2 = (p₂.val i).2 := by
        simpa [embed] using hn
      exact Prod.ext (by omega) hn'
    · have hi₂ : ¬ i.val < (splitIdx p₂).val := hs_val ▸ hi
      have h10 : (p₁.val i).1 = 0 := by
        have := hp_fst_nonneg p₁ i
        have := mt (hp_pos_iff p₁ i).mp hi
        omega
      have h20 : (p₂.val i).1 = 0 := by
        have := hp_fst_nonneg p₂ i
        have := mt (hp_pos_iff p₂ i).mp hi₂
        omega
      have h1_pos : 0 < (p₁.val i).2 := by
        rcases Prod.Lex.toLex_lt_toLex.mp (p₁.property.2 i) with h | ⟨_, h⟩
        · omega
        · exact h
      have h2_pos : 0 < (p₂.val i).2 := by
        rcases Prod.Lex.toLex_lt_toLex.mp (p₂.property.2 i) with h | ⟨_, h⟩
        · omega
        · exact h
      have hj1 : i.val - (splitIdx p₁).val < r - (splitIdx p₁).val :=
        Nat.sub_lt_sub_right (not_lt.mp hi) i.isLt
      have hj2 : i.val - (splitIdx p₁).val < r - (splitIdx p₂).val := hs_val ▸ hj1
      have hn1 := eisSlice_sigma_lower_eq heq hj1 hj2
      have hn' : ((p₁.val i).2 - 1).toNat = ((p₂.val i).2 - 1).toNat := by
        have hi_eq₁ : (⟨(splitIdx p₁).val + (i.val - (splitIdx p₁).val), by omega⟩ : Fin r) = i :=
          Fin.ext (by dsimp only; omega)
        have hi_eq₂ : (⟨(splitIdx p₂).val + (i.val - (splitIdx p₁).val), by omega⟩ : Fin r) = i :=
          Fin.ext (by dsimp only; omega)
        simpa [embed, hi_eq₁, hi_eq₂] using hn1
      exact Prod.ext (h10.trans h20.symm) (by omega)
  refine (hSigma_sum.comp_injective hembed_inj).congr fun p ↦ ?_
  dsimp only [Function.comp_apply, eisChainLexEquiv_symm_apply_val]
  rw [norm_prod]
  let s := splitIdx p
  let eFinSum : Fin s.val ⊕ Fin (r - s.val) ≃ Fin r :=
    (finSumFinEquiv).trans (finCongr (by have := Nat.lt_succ_iff.mp s.isLt; omega))
  let g : Fin s.val ⊕ Fin (r - s.val) → ℝ
    | .inl i =>
      1 / ‖eisLattice τ (((embed p).2.1.1.val i + 1 : ℤ), (embed p).2.1.2 i)‖ ^ k[i.val]
    | .inr j =>
      1 / ‖eisLattice τ (0, ((embed p).2.2.val j + 1 : ℤ))‖ ^ k[s.val + j.val]
  refine (Fintype.prod_sum_type g).symm.trans (Fintype.prod_equiv eFinSum g
      (fun j : Fin r ↦ ‖1 / (eisLattice τ (p.val j)) ^ k[j]‖) fun x ↦ ?_)
  cases x with
  | inl i =>
    have hi_pos := (hp_pos_iff p ⟨i.val, by omega⟩).mpr i.isLt
    have hfst : (((((p.val ⟨i.val, by omega⟩).1 - 1).toNat : ℕ) : ℤ) + 1) =
        (p.val ⟨i.val, by omega⟩).1 := by omega
    have hpi : p.val ⟨i.val, by omega⟩ =
        (((((p.val ⟨i.val, by omega⟩).1 - 1).toNat : ℕ) : ℤ) + 1, (p.val ⟨i.val, by omega⟩).2) :=
      Prod.ext hfst.symm rfl
    have hfin : eFinSum (Sum.inl i) = ⟨i.val, by omega⟩ := Fin.ext (by simp [eFinSum])
    rw [hfin]
    dsimp only [g, embed, s]
    rw [← hpi, norm_div, norm_one, norm_pow]
    rfl
  | inr j =>
    let idx : Fin r := ⟨s.val + j.val, by omega⟩
    have hfst : (p.val idx).1 = 0 := by
      have hnn := hp_fst_nonneg p idx
      have hnot : ¬ idx.val < s.val := by dsimp [idx]; omega
      have hnp := mt (hp_pos_iff p idx).mp hnot
      omega
    have hsnd_pos : 0 < (p.val idx).2 := by
      rcases Prod.Lex.toLex_lt_toLex.mp (p.property.2 idx) with h | ⟨_, h⟩
      · omega
      · exact h
    have hsnd : (((((p.val idx).2 - 1).toNat : ℕ) : ℤ) + 1) = (p.val idx).2 := by omega
    have hpi : p.val idx = (0, (((((p.val idx).2 - 1).toNat : ℕ) : ℤ) + 1)) :=
      Prod.ext hfst hsnd.symm
    have hfin : eFinSum (Sum.inr j) = idx := Fin.ext (by simp [eFinSum, idx])
    rw [hfin]
    dsimp only [g, embed, s]
    rw [← hpi, norm_div, norm_one, norm_pow]
    rfl

/-- Unconditional summability of multiple Eisenstein series for $k_1 \ge 3$ and
$k_2, \dots, k_r \ge 2$. -/
theorem summable_multipleEisensteinSeries {k : List ℕ}
    (hhead : ∀ hne : k ≠ [], 3 ≤ k.head hne) (htail : ∀ c ∈ k.tail, 2 ≤ c) (τ : ℍ) :
    Summable (fun p : {p : Fin k.length → ℤ × ℤ //
      (∀ ⦃i j : Fin k.length⦄, i < j →
        latticeGt (eisLattice τ (p i)) (eisLattice τ (p j))) ∧
        ∀ i : Fin k.length, isPosCone (eisLattice τ (p i))} ↦
      ∏ i : Fin k.length, 1 / (eisLattice τ (p.val i)) ^ k[i]) :=
  (summable_norm_multipleEisensteinSeries hhead htail τ).of_norm

end Convergence

end PaperLib.MultipleEisenstein
