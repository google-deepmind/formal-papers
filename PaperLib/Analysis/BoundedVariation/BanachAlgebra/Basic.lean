module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import PaperLib.Analysis.BoundedVariation.PVariation.Calculus
import Mathlib.Analysis.Normed.Operator.NNNorm
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Pointwise Bounded-Variation Banach Spaces and Functoriality

This module constructs the bundled Banach space `BoundedVariationFun α E` of functions `f : α → E`
of globally bounded pointwise variation on a linearly ordered domain `α`, equipped with the
supremum-plus-variation norm `‖f‖ = f.supNorm + f.variation`, proves its completeness when `E` is
complete, and establishes contravariant order-monotone/antitone precomposition and covariant
continuous-linear/isometric postcomposition functoriality.

## Main declarations

* `BoundedVariationOn.norm_le_add_toReal_eVariationOn`, `BoundedVariationOn.bddAbove_image_norm`,
  `BoundedVariationOn.bddAbove_range_norm`: uniform norm boundedness from finite variation.
* `BoundedVariationFun`, `BoundedVariationFun.supNorm`, `BoundedVariationFun.variation`,
  `BoundedVariationFun.const`: bundled functions `α → E` of bounded variation on `Set.univ` with
  uniform norm, real total variation, and constant embedding.
* `BoundedVariationFun.instNormedAddCommGroup`, `BoundedVariationFun.instNormedSpace`,
  `BoundedVariationFun.instCompleteSpace`, `BoundedVariationFun.evalCLM`,
  `BoundedVariationFun.constCLM`: Banach-space structure (`‖f‖ = f.supNorm + f.variation`) and
  canonical evaluation and constant continuous linear maps.
* `BoundedVariationFun.compMonotoneCLM`, `BoundedVariationFun.compAntitoneCLM`,
  `BoundedVariationFun.postcompCLM`, `BoundedVariationFun.postcompCLE`,
  `BoundedVariationFun.postcompLIE`: order-monotonicity and continuous-linear/isometric
  functoriality.

## References

* Nahid Bayati, Fereshteh Sady, *Multiplicative spectral functions on some Banach function
  algebras*, arXiv:2605.04575 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### Uniform norm boundedness from `BoundedVariationOn` -/

section UnbundledVariation

variable {α : Type*} [LinearOrder α]

namespace BoundedVariationOn

variable {E : Type*} [SeminormedAddCommGroup E]

/-- On `s ⊆ α`, `‖f x‖ ≤ ‖f x₀‖ + (eVariationOn f s).toReal` for any `x, x₀ ∈ s`. -/
theorem norm_le_add_toReal_eVariationOn {f : α → E} {s : Set α} (hf : BoundedVariationOn f s)
    {x x₀ : α} (hx : x ∈ s) (hx₀ : x₀ ∈ s) :
    ‖f x‖ ≤ ‖f x₀‖ + (eVariationOn f s).toReal :=
  calc
    ‖f x‖ = ‖f x₀ + (f x - f x₀)‖ := by rw [add_sub_cancel]
    _ ≤ ‖f x₀‖ + dist (f x) (f x₀) := by rw [dist_eq_norm]; exact norm_add_le _ _
    _ ≤ ‖f x₀‖ + (eVariationOn f s).toReal := by gcongr; exact hf.dist_le hx hx₀

/-- If `f : α → E` has bounded variation on `s ⊆ α`, then `{‖f x‖ | x ∈ s}` is bounded above. -/
theorem bddAbove_image_norm {f : α → E} {s : Set α} (hf : BoundedVariationOn f s) :
    BddAbove ((fun x ↦ ‖f x‖) '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · refine ⟨‖f x₀‖ + (eVariationOn f s).toReal, ?_⟩
    rintro _ ⟨x, hx, rfl⟩; exact hf.norm_le_add_toReal_eVariationOn hx hx₀

/-- If `f : α → E` has bounded variation on `Set.univ`, then `Set.range (fun x ↦ ‖f x‖)` is bounded
above in `ℝ`. -/
theorem bddAbove_range_norm {f : α → E} (hf : BoundedVariationOn f univ) :
    BddAbove (range fun x ↦ ‖f x‖) := by rw [← image_univ]; exact hf.bddAbove_image_norm

end BoundedVariationOn

end UnbundledVariation

/-! ### Bundled pointwise bounded-variation space `BoundedVariationFun` -/

/-- Bundled functions `α → E` of globally bounded pointwise variation on `Set.univ`, equipped with
the supremum-plus-variation norm `‖f‖ = (⨆ x, ‖f x‖) + (eVariationOn f Set.univ).toReal`. -/
structure BoundedVariationFun (α : Type*) (E : Type*) [LinearOrder α] [NormedAddCommGroup E] where
  /-- The underlying function `α → E`. -/
  toFun : α → E
  /-- Global finiteness of the pointwise total variation on `Set.univ`. -/
  boundedVariationOn_univ' : BoundedVariationOn toFun univ

namespace BoundedVariationFun

section NormedAddCommGroup

variable {α E : Type*} [LinearOrder α] [NormedAddCommGroup E]

/-- `BoundedVariationFun α E` coerces to functions `α → E` with injective coercion. -/
instance instFunLike : DFunLike (BoundedVariationFun α E) α (fun _ ↦ E) where
  coe := BoundedVariationFun.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Two elements of `BoundedVariationFun α E` are equal iff they agree pointwise. -/
@[ext] theorem ext {f g : BoundedVariationFun α E} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =] theorem mk_apply (f : α → E) (hf : BoundedVariationOn f univ) (x : α) :
    (⟨f, hf⟩ : BoundedVariationFun α E) x = f x := (rfl)

/-- Coercion to a function of `BoundedVariationFun.mk f hf` is `f`. -/
theorem coe_mk (f : α → E) (hf : BoundedVariationOn f univ) :
    ((⟨f, hf⟩ : BoundedVariationFun α E) : α → E) = f := (rfl)

/-- Every `f : BoundedVariationFun α E` has bounded variation on `Set.univ`. -/
theorem boundedVariationOn (f : BoundedVariationFun α E) : BoundedVariationOn f univ :=
  f.boundedVariationOn_univ'

/-- The extended variation of `f : BoundedVariationFun α E` on `Set.univ` is finite. -/
theorem eVariationOn_ne_top (f : BoundedVariationFun α E) : eVariationOn f univ ≠ ⊤ :=
  f.boundedVariationOn

/-- The pointwise norms `x ↦ ‖f x‖` of `f : BoundedVariationFun α E` are bounded above in `ℝ`. -/
theorem bddAbove_range_norm (f : BoundedVariationFun α E) : BddAbove (range fun x ↦ ‖f x‖) :=
  f.boundedVariationOn.bddAbove_range_norm

/-- Uniform supremum norm `⨆ x : α, ‖f x‖` (`0` when `IsEmpty α`). -/
def supNorm (f : BoundedVariationFun α E) : ℝ := ⨆ x : α, ‖f x‖

/-- Defining formula `f.supNorm = ⨆ x : α, ‖f x‖` for the uniform norm. -/
theorem supNorm_def (f : BoundedVariationFun α E) : f.supNorm = ⨆ x : α, ‖f x‖ := (rfl)

/-- Real-valued global total variation `(eVariationOn f Set.univ).toReal` of `f`. -/
def variation (f : BoundedVariationFun α E) : ℝ := (eVariationOn f univ).toReal

/-- Defining formula `f.variation = (eVariationOn f Set.univ).toReal` for the total variation. -/
theorem variation_def (f : BoundedVariationFun α E) :
    f.variation = (eVariationOn f univ).toReal := (rfl)

@[simp, grind =] theorem ofReal_variation (f : BoundedVariationFun α E) :
    ENNReal.ofReal f.variation = eVariationOn f univ := ENNReal.ofReal_toReal f.boundedVariationOn

@[simp] theorem supNorm_of_isEmpty [IsEmpty α] (f : BoundedVariationFun α E) : f.supNorm = 0 :=
  Real.iSup_of_isEmpty _

/-- The uniform norm `f.supNorm` is always nonnegative, including when `α` is empty. -/
theorem supNorm_nonneg (f : BoundedVariationFun α E) : 0 ≤ f.supNorm := by
  rcases isEmpty_or_nonempty α with hα | hα
  · exact (supNorm_of_isEmpty f).ge
  · obtain ⟨x₀⟩ := hα; exact (norm_nonneg (f x₀)).trans (le_ciSup f.bddAbove_range_norm x₀)

/-- The real-valued total variation `f.variation` is always nonnegative. -/
theorem variation_nonneg (f : BoundedVariationFun α E) : 0 ≤ f.variation := ENNReal.toReal_nonneg

/-- Every pointwise value `‖f x‖` is bounded above by `f.supNorm`. -/
theorem norm_apply_le_supNorm (f : BoundedVariationFun α E) (x : α) : ‖f x‖ ≤ f.supNorm :=
  le_ciSup f.bddAbove_range_norm x

/-- Characterization of upper bounds `f.supNorm ≤ M` for `0 ≤ M`. -/
theorem supNorm_le_iff {f : BoundedVariationFun α E} {M : ℝ} (hM : 0 ≤ M) :
    f.supNorm ≤ M ↔ ∀ x, ‖f x‖ ≤ M := by
  refine ⟨fun h x ↦ (f.norm_apply_le_supNorm x).trans h, fun h ↦ ?_⟩
  rcases isEmpty_or_nonempty α with hα | hα
  · rwa [supNorm_of_isEmpty]
  · exact ciSup_le h

/-- Oscillation between any two points `x, y : α` is bounded by `f.variation`. -/
theorem dist_apply_le_variation (f : BoundedVariationFun α E) (x y : α) :
    dist (f x) (f y) ≤ f.variation := f.boundedVariationOn.dist_le (mem_univ x) (mem_univ y)

/-- Norm increment `‖f x - f y‖` between any two points `x, y : α` is bounded by `f.variation`. -/
theorem norm_sub_apply_le_variation (f : BoundedVariationFun α E) (x y : α) :
    ‖f x - f y‖ ≤ f.variation := by rw [← dist_eq_norm]; exact f.dist_apply_le_variation x y

/-- The constant function `x ↦ c` as an element of `BoundedVariationFun α E`. -/
def const (c : E) : BoundedVariationFun α E :=
  ⟨fun _ ↦ c, by
    rw [BoundedVariationOn,
      eVariationOn.constant_on (subsingleton_of_forall_eq c (by rintro _ ⟨_, _, rfl⟩; rfl))]
    exact ENNReal.zero_ne_top⟩

@[simp, grind =] theorem const_apply (c : E) (x : α) :
    (const c : BoundedVariationFun α E) x = c := (rfl)

/-- Function coercion of `const c` is `Function.const α c`. -/
theorem coe_const (c : E) :
    ((const c : BoundedVariationFun α E) : α → E) = Function.const α c := (rfl)

@[simp, grind =] theorem variation_const (c : E) : (const (α := α) c).variation = 0 := by
  change (eVariationOn (fun _ : α ↦ c) univ).toReal = 0
  rw [eVariationOn.constant_on (subsingleton_of_forall_eq c (by rintro _ ⟨_, _, rfl⟩; rfl)),
    ENNReal.toReal_zero]

/-- The uniform norm of a constant function is at most `‖c‖`. -/
theorem supNorm_const_le (c : E) : (const (α := α) c).supNorm ≤ ‖c‖ :=
  (supNorm_le_iff (norm_nonneg c)).mpr fun _ ↦ le_rfl

@[simp, grind =] theorem supNorm_const [Nonempty α] (c : E) :
    (const (α := α) c).supNorm = ‖c‖ := by
  obtain ⟨x₀⟩ := ‹Nonempty α›
  exact le_antisymm (supNorm_const_le c) ((const c).norm_apply_le_supNorm x₀)

/-- Zero element of `BoundedVariationFun α E`. -/
instance instZero : Zero (BoundedVariationFun α E) := ⟨const 0⟩

/-- Pointwise addition on `BoundedVariationFun α E`. -/
instance instAdd : Add (BoundedVariationFun α E) where
  add f g := ⟨(⇑f + ⇑g : α → E), by
    exact _root_.BoundedVariationOn.add f.boundedVariationOn g.boundedVariationOn⟩

/-- Pointwise negation on `BoundedVariationFun α E`. -/
instance instNeg : Neg (BoundedVariationFun α E) where
  neg f := ⟨(-⇑f : α → E), by rw [BoundedVariationOn, eVariationOn.neg]; exact f.boundedVariationOn⟩

/-- Pointwise subtraction on `BoundedVariationFun α E`. -/
instance instSub : Sub (BoundedVariationFun α E) where
  sub f g := ⟨(⇑f - ⇑g : α → E), by
    exact _root_.BoundedVariationOn.sub f.boundedVariationOn g.boundedVariationOn⟩

private lemma boundedVariationOn_nsmul (n : ℕ) (f : BoundedVariationFun α E) :
    BoundedVariationOn (n • ⇑f) univ := by
  induction n with
  | zero => rw [zero_smul]; exact (const (α := α) (0 : E)).boundedVariationOn
  | succ k ih => rw [succ_nsmul]; exact _root_.BoundedVariationOn.add ih f.boundedVariationOn

private lemma boundedVariationOn_zsmul (n : ℤ) (f : BoundedVariationFun α E) :
    BoundedVariationOn (n • ⇑f) univ := by
  cases n with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using boundedVariationOn_nsmul k f
  | negSucc k =>
    rw [negSucc_zsmul, BoundedVariationOn, eVariationOn.neg]
    exact boundedVariationOn_nsmul (k + 1) f

/-- Pointwise `ℕ`-scalar multiplication on `BoundedVariationFun α E`. -/
instance instNSMul : SMul ℕ (BoundedVariationFun α E) where
  smul n f := ⟨n • ⇑f, by exact boundedVariationOn_nsmul n f⟩

/-- Pointwise `ℤ`-scalar multiplication on `BoundedVariationFun α E`. -/
instance instZSMul : SMul ℤ (BoundedVariationFun α E) where
  smul n f := ⟨n • ⇑f, by exact boundedVariationOn_zsmul n f⟩

@[simp, grind =] theorem zero_apply (x : α) : (0 : BoundedVariationFun α E) x = 0 := (rfl)

@[simp, grind =] theorem add_apply (f g : BoundedVariationFun α E) (x : α) :
    (f + g) x = f x + g x := (rfl)

@[simp, grind =] theorem neg_apply (f : BoundedVariationFun α E) (x : α) : (-f) x = -f x := (rfl)

@[simp, grind =] theorem sub_apply (f g : BoundedVariationFun α E) (x : α) :
    (f - g) x = f x - g x := (rfl)

@[simp, grind =] theorem nsmul_apply (n : ℕ) (f : BoundedVariationFun α E) (x : α) :
    (n • f) x = n • f x := (rfl)

@[simp, grind =] theorem zsmul_apply (n : ℤ) (f : BoundedVariationFun α E) (x : α) :
    (n • f) x = n • f x := (rfl)

/-- Function coercion of `0 : BoundedVariationFun α E` is `0`. -/
theorem coe_zero : ((0 : BoundedVariationFun α E) : α → E) = 0 := (rfl)

/-- Function coercion distributes over addition on `BoundedVariationFun α E`. -/
theorem coe_add (f g : BoundedVariationFun α E) : ⇑(f + g) = ⇑f + ⇑g := (rfl)

/-- Function coercion commutes with negation on `BoundedVariationFun α E`. -/
theorem coe_neg (f : BoundedVariationFun α E) : ⇑(-f) = -⇑f := (rfl)

/-- Function coercion distributes over subtraction on `BoundedVariationFun α E`. -/
theorem coe_sub (f g : BoundedVariationFun α E) : ⇑(f - g) = ⇑f - ⇑g := (rfl)

/-- Function coercion commutes with `ℕ`-scalar multiplication on `BoundedVariationFun α E`. -/
theorem coe_nsmul (n : ℕ) (f : BoundedVariationFun α E) : ⇑(n • f) = n • ⇑f := (rfl)

/-- Function coercion commutes with `ℤ`-scalar multiplication on `BoundedVariationFun α E`. -/
theorem coe_zsmul (n : ℤ) (f : BoundedVariationFun α E) : ⇑(n • f) = n • ⇑f := (rfl)

/-- Pointwise additive commutative group structure on `BoundedVariationFun α E`. -/
instance instAddCommGroup : AddCommGroup (BoundedVariationFun α E) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun f n ↦ coe_nsmul n f) (fun f n ↦ coe_zsmul n f)

@[simp, grind =] theorem const_zero : const (α := α) (0 : E) = 0 := (rfl)

@[simp, grind =] theorem const_add (c d : E) : const (α := α) (c + d) = const c + const d :=
  ext fun _ ↦ rfl

@[simp, grind =] theorem const_neg (c : E) : const (α := α) (-c) = -const c := ext fun _ ↦ rfl

@[simp, grind =] theorem const_sub (c d : E) : const (α := α) (c - d) = const c - const d :=
  ext fun _ ↦ rfl

@[simp, grind =] theorem supNorm_zero : (0 : BoundedVariationFun α E).supNorm = 0 :=
  le_antisymm ((supNorm_const_le (α := α) (0 : E)).trans_eq norm_zero) (supNorm_nonneg 0)

@[simp, grind =] theorem variation_zero : (0 : BoundedVariationFun α E).variation = 0 :=
  variation_const 0

@[simp, grind =] theorem supNorm_neg (f : BoundedVariationFun α E) : (-f).supNorm = f.supNorm := by
  simp only [supNorm_def, neg_apply, norm_neg]

@[simp, grind =] theorem variation_neg (f : BoundedVariationFun α E) :
    (-f).variation = f.variation := by rw [variation_def, variation_def, coe_neg, eVariationOn.neg]

/-- Subadditivity of `supNorm` under addition. -/
theorem supNorm_add_le (f g : BoundedVariationFun α E) :
    (f + g).supNorm ≤ f.supNorm + g.supNorm :=
  (supNorm_le_iff (add_nonneg f.supNorm_nonneg g.supNorm_nonneg)).mpr fun x ↦
    (norm_add_le (f x) (g x)).trans (add_le_add (f.norm_apply_le_supNorm x)
      (g.norm_apply_le_supNorm x))

/-- Subadditivity of `variation` under addition. -/
theorem variation_add_le (f g : BoundedVariationFun α E) :
    (f + g).variation ≤ f.variation + g.variation := by
  rw [variation_def, variation_def, variation_def, coe_add,
    ← ENNReal.toReal_add f.boundedVariationOn g.boundedVariationOn]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨f.boundedVariationOn, g.boundedVariationOn⟩)
    eVariationOn.add_le

/-- Supremum-plus-variation norm `‖f‖ = f.supNorm + f.variation` on `BoundedVariationFun α E`. -/
instance instNorm : Norm (BoundedVariationFun α E) where norm f := f.supNorm + f.variation

/-- Distance `dist f g = ‖f - g‖` on `BoundedVariationFun α E`. -/
instance instDist : Dist (BoundedVariationFun α E) where dist f g := ‖f - g‖

/-- Defining formula `‖f‖ = f.supNorm + f.variation` on `BoundedVariationFun α E`. -/
theorem norm_def (f : BoundedVariationFun α E) : ‖f‖ = f.supNorm + f.variation := (rfl)

/-- `BoundedVariationFun α E` is a normed additive commutative group under
`‖f‖ = f.supNorm + f.variation` and `dist f g = ‖f - g‖`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (BoundedVariationFun α E) where
  dist f g := ‖f - g‖
  dist_self f := by rw [sub_self, norm_def, supNorm_zero, variation_zero, add_zero]
  dist_comm f g := by rw [← neg_sub g f, norm_def, norm_def, supNorm_neg, variation_neg]
  dist_triangle f g h := by
    rw [show f - h = (f - g) + (g - h) by abel, norm_def, norm_def, norm_def]
    linarith [supNorm_add_le (f - g) (g - h), variation_add_le (f - g) (g - h)]
  eq_of_dist_eq_zero {f g} h := sub_eq_zero.mp <| ext fun x ↦ by
    rw [zero_apply, ← norm_le_zero_iff]
    exact ((f - g).norm_apply_le_supNorm x).trans <| by
      rw [norm_def] at h; linarith [(f - g).variation_nonneg]
  dist_eq f g := by
    rw [show -f + g = -(f - g) by abel, norm_def, norm_def, supNorm_neg, variation_neg]

/-- The uniform supremum norm is bounded above by `‖f‖`. -/
theorem supNorm_le_norm (f : BoundedVariationFun α E) : f.supNorm ≤ ‖f‖ :=
  le_add_of_nonneg_right f.variation_nonneg

/-- The total variation is bounded above by `‖f‖`. -/
theorem variation_le_norm (f : BoundedVariationFun α E) : f.variation ≤ ‖f‖ :=
  le_add_of_nonneg_left f.supNorm_nonneg

/-- Pointwise norm evaluation `‖f x‖` is bounded above by `‖f‖`. -/
theorem norm_apply_le_norm (f : BoundedVariationFun α E) (x : α) : ‖f x‖ ≤ ‖f‖ :=
  (f.norm_apply_le_supNorm x).trans f.supNorm_le_norm

/-- Upper-bound characterization of `‖f‖ ≤ C` in terms of `f.supNorm + f.variation ≤ C`. -/
theorem norm_le_iff {f : BoundedVariationFun α E} {C : ℝ} :
    ‖f‖ ≤ C ↔ f.supNorm + f.variation ≤ C := Iff.rfl

/-- The norm of a constant function is at most the norm of its value. -/
theorem norm_const_le (c : E) : ‖(const c : BoundedVariationFun α E)‖ ≤ ‖c‖ := by
  rw [norm_def, variation_const, add_zero]; exact supNorm_const_le c

@[simp, grind =] theorem norm_const [Nonempty α] (c : E) :
    ‖(const c : BoundedVariationFun α E)‖ = ‖c‖ := by
  rw [norm_def, supNorm_const, variation_const, add_zero]

@[simp] theorem norm_of_isEmpty [IsEmpty α] (f : BoundedVariationFun α E) : ‖f‖ = 0 := by
  have hf0 : f = 0 := ext fun x ↦ IsEmpty.elim ‹IsEmpty α› x; rw [hf0, norm_zero]

end NormedAddCommGroup

/-! ### Real normed vector space structure -/

section NormedSpace

variable {α E : Type*} [LinearOrder α] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise real scalar multiplication on `BoundedVariationFun α E`. -/
instance instSMul : SMul ℝ (BoundedVariationFun α E) where
  smul c f := ⟨(c • ⇑f : α → E), by
    rw [BoundedVariationOn, ← ePVariationOn_one, ePVariationOn_const_smul zero_le_one,
      ENNReal.rpow_one, ePVariationOn_one]
    exact ENNReal.mul_ne_top eNorm_ne_top f.boundedVariationOn⟩

@[simp, grind =] theorem smul_apply (c : ℝ) (f : BoundedVariationFun α E) (x : α) :
    (c • f) x = c • f x := (rfl)

/-- Function coercion commutes with real scalar multiplication on `BoundedVariationFun α E`. -/
theorem coe_smul (c : ℝ) (f : BoundedVariationFun α E) : ⇑(c • f) = c • ⇑f := (rfl)

@[simp, grind =] theorem const_smul (c : ℝ) (v : E) : const (α := α) (c • v) = c • const v :=
  ext fun _ ↦ rfl

/-- Real module structure on `BoundedVariationFun α E`. -/
instance instModule : Module ℝ (BoundedVariationFun α E) :=
  DFunLike.coe_injective.module ℝ
    { toFun := DFunLike.coe, map_zero' := coe_zero, map_add' := coe_add } coe_smul

@[simp, grind =] theorem variation_smul (c : ℝ) (f : BoundedVariationFun α E) :
    (c • f).variation = ‖c‖ * f.variation := by
  rw [variation_def, coe_smul, ← ePVariationOn_one, ePVariationOn_const_smul zero_le_one,
    ENNReal.rpow_one, ePVariationOn_one, ENNReal.toReal_mul, toReal_eNorm, variation_def]

@[simp, grind =] theorem supNorm_smul (c : ℝ) (f : BoundedVariationFun α E) :
    (c • f).supNorm = ‖c‖ * f.supNorm := by
  rcases isEmpty_or_nonempty α with hα | hα
  · simp
  · refine le_antisymm
      ((supNorm_le_iff (mul_nonneg (norm_nonneg c) f.supNorm_nonneg)).mpr fun x ↦ by
        rw [smul_apply, norm_smul]
        exact mul_le_mul_of_nonneg_left (f.norm_apply_le_supNorm x) (norm_nonneg c)) ?_
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hpos, supNorm_le_iff (div_nonneg (c • f).supNorm_nonneg hpos.le)]
      intro x; rw [le_div_iff₀' hpos, ← norm_smul, ← smul_apply]
      exact (c • f).norm_apply_le_supNorm x

/-- `BoundedVariationFun α E` is a real normed space under `‖f‖ = f.supNorm + f.variation`. -/
instance instNormedSpace : NormedSpace ℝ (BoundedVariationFun α E) where
  norm_smul_le c f := by rw [norm_def, norm_def, supNorm_smul, variation_smul, mul_add]

/-- Pointwise evaluation at `x : α` as a continuous linear map `BoundedVariationFun α E →L[ℝ] E`. -/
def evalCLM (x : α) : BoundedVariationFun α E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f x, map_add' := fun f g ↦ add_apply f g x,
      map_smul' := fun c f ↦ smul_apply c f x }
    1 fun f ↦ by rw [one_mul]; exact f.norm_apply_le_norm x

@[simp, grind =] theorem evalCLM_apply (x : α) (f : BoundedVariationFun α E) :
    evalCLM x f = f x := (rfl)

/-- Pointwise evaluation `evalCLM x` has operator norm at most `1`. -/
theorem norm_evalCLM_le_one (x : α) : ‖evalCLM (E := E) x‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Constant embedding `E →L[ℝ] BoundedVariationFun α E` as a continuous linear map. -/
def constCLM : E →L[ℝ] BoundedVariationFun α E :=
  LinearMap.mkContinuous { toFun := const, map_add' := const_add, map_smul' := const_smul }
    1 fun c ↦ by rw [one_mul]; exact norm_const_le (α := α) c

@[simp, grind =] theorem constCLM_apply (c : E) : constCLM (α := α) c = const c := (rfl)

/-- Constant embedding `constCLM` has operator norm at most `1`. -/
theorem norm_constCLM_le_one : ‖constCLM (α := α) (E := E)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end NormedSpace

/-! ### Completeness (Banach space structure) -/

section CompleteSpace

variable {α E : Type*} [LinearOrder α] [NormedAddCommGroup E]

private lemma eVariationOn_sub_limit_le {u : ℕ → BoundedVariationFun α E} {F : α → E}
    (hF : ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (F x))) (N M : ℕ) {C : ℝ}
    (hbound : ∀ n ≥ N, ‖u n - u M‖ ≤ C) :
    eVariationOn (F - ⇑(u M)) univ ≤ ENNReal.ofReal C := by
  have hev : ∀ᶠ n in atTop, eVariationOn (⇑(u n) - ⇑(u M)) univ ≤ ENNReal.ofReal C := by
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [← coe_sub, ← ofReal_variation]
    exact ENNReal.ofReal_le_ofReal ((u n - u M).variation_le_norm.trans (hbound n hn))
  have hlim := TauCeti.eVariationOn_le_liminf_of_eventually_le
    (f := F - ⇑(u M)) (F := fun n ↦ ⇑(u n) - ⇑(u M)) (u := fun _ : ℕ ↦ ENNReal.ofReal C) hev
    (fun x _ ↦ (hF x).sub tendsto_const_nhds)
  rwa [liminf_const] at hlim

/-- When `E` is complete, `BoundedVariationFun α E` is complete under `‖f‖ = f.supNorm +
f.variation`. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (BoundedVariationFun α E) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hpt : ∀ x, ∃ y, Tendsto (fun n ↦ u n x) atTop (𝓝 y) := fun x ↦ by
      have hlip : LipschitzWith 1 (fun f : BoundedVariationFun α E ↦ f x) :=
        LipschitzWith.of_dist_le_mul fun f g ↦ by
          rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← sub_apply]
          exact (f - g).norm_apply_le_norm x
      exact cauchySeq_tendsto_of_complete (hlip.uniformContinuous.comp_cauchySeq hu)
    choose F hF using hpt
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
    have hsub_bv : BoundedVariationOn (F - ⇑(u N₀)) univ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eVariationOn_sub_limit_le hF N₀ N₀ fun n hn ↦ by
        simpa only [dist_eq_norm] using (hN₀ n hn N₀ le_rfl).le)
    have hF_bv : BoundedVariationOn F univ := by
      have heq : F = (F - ⇑(u N₀)) + ⇑(u N₀) := funext fun x ↦ (sub_add_cancel (F x) (u N₀ x)).symm
      rw [heq]; exact _root_.BoundedVariationOn.add hsub_bv (u N₀).boundedVariationOn
    let f : BoundedVariationFun α E := ⟨F, hF_bv⟩
    refine ⟨f, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 4) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hbound : ∀ m ≥ N, ‖u m - u n‖ ≤ ε / 4 := fun m hm ↦ by
      simpa only [dist_eq_norm] using (hN m hm n hn).le
    have hvar : (f - u n).variation ≤ ε / 4 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (eVariationOn_sub_limit_le hF N n hbound)
    have hsup : (f - u n).supNorm ≤ ε / 4 :=
      (supNorm_le_iff (by positivity)).mpr fun x ↦
        le_of_tendsto (((hF x).sub tendsto_const_nhds).norm)
          (eventually_ge_atTop N |>.mono fun m hm ↦ by
            rw [← sub_apply]; exact ((u m - u n).norm_apply_le_norm x).trans (hbound m hm))
    rw [dist_comm, dist_eq_norm, norm_def]; linarith

end CompleteSpace

/-! ### Order-preserving, order-reversing, and continuous-linear functoriality -/

section Functoriality

variable {α β γ E F G : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Contravariant precomposition `f ↦ f ∘ φ` along a monotone map `φ : β → α` as a continuous
linear map of operator norm at most `1`. -/
def compMonotoneCLM (φ : β → α) (hφ : Monotone φ) :
    BoundedVariationFun α E →L[ℝ] BoundedVariationFun β E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨⇑f ∘ φ, by
        exact ne_top_of_le_ne_top f.boundedVariationOn
          (eVariationOn.comp_le_of_monotoneOn f φ (hφ.monotoneOn univ) (mapsTo_univ φ _))⟩
      map_add' := fun _ _ ↦ ext fun _ ↦ rfl, map_smul' := fun _ _ ↦ ext fun _ ↦ rfl }
    1 fun f ↦ by
      let g : BoundedVariationFun β E := ⟨⇑f ∘ φ, ne_top_of_le_ne_top f.boundedVariationOn
        (eVariationOn.comp_le_of_monotoneOn f φ (hφ.monotoneOn univ) (mapsTo_univ φ _))⟩
      change ‖g‖ ≤ 1 * ‖f‖; rw [one_mul, norm_def, norm_def]
      exact add_le_add
        ((supNorm_le_iff (f := g) f.supNorm_nonneg).mpr fun y ↦ f.norm_apply_le_supNorm (φ y))
        (ENNReal.toReal_mono f.boundedVariationOn
          (eVariationOn.comp_le_of_monotoneOn f φ (hφ.monotoneOn univ) (mapsTo_univ φ _)))

@[simp, grind =] theorem compMonotoneCLM_apply (φ : β → α) (hφ : Monotone φ)
    (f : BoundedVariationFun α E) (y : β) : compMonotoneCLM φ hφ f y = f (φ y) := (rfl)

/-- `compMonotoneCLM φ hφ` has operator norm at most `1`. -/
theorem norm_compMonotoneCLM_le (φ : β → α) (hφ : Monotone φ) :
    ‖compMonotoneCLM (E := E) φ hφ‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp] theorem compMonotoneCLM_id (hφ : Monotone (id : α → α)) :
    compMonotoneCLM (E := E) (id : α → α) hφ =
      ContinuousLinearMap.id ℝ (BoundedVariationFun α E) := by ext f x; simp

@[simp] theorem compMonotoneCLM_comp (φ : β → α) (hφ : Monotone φ) (ψ : γ → β) (hψ : Monotone ψ) :
    (compMonotoneCLM (E := E) ψ hψ).comp (compMonotoneCLM φ hφ) =
      compMonotoneCLM (φ ∘ ψ) (hφ.comp hψ) := by ext f z; simp

/-- Contravariant precomposition `f ↦ f ∘ φ` along an antitone map `φ : β → α` as a continuous
linear map of operator norm at most `1`. -/
def compAntitoneCLM (φ : β → α) (hφ : Antitone φ) :
    BoundedVariationFun α E →L[ℝ] BoundedVariationFun β E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨⇑f ∘ φ, by
        exact ne_top_of_le_ne_top f.boundedVariationOn
          (eVariationOn.comp_le_of_antitoneOn f φ (hφ.antitoneOn univ) (mapsTo_univ φ _))⟩
      map_add' := fun _ _ ↦ ext fun _ ↦ rfl, map_smul' := fun _ _ ↦ ext fun _ ↦ rfl }
    1 fun f ↦ by
      let g : BoundedVariationFun β E := ⟨⇑f ∘ φ, ne_top_of_le_ne_top f.boundedVariationOn
        (eVariationOn.comp_le_of_antitoneOn f φ (hφ.antitoneOn univ) (mapsTo_univ φ _))⟩
      change ‖g‖ ≤ 1 * ‖f‖; rw [one_mul, norm_def, norm_def]
      exact add_le_add
        ((supNorm_le_iff (f := g) f.supNorm_nonneg).mpr fun y ↦ f.norm_apply_le_supNorm (φ y))
        (ENNReal.toReal_mono f.boundedVariationOn
          (eVariationOn.comp_le_of_antitoneOn f φ (hφ.antitoneOn univ) (mapsTo_univ φ _)))

@[simp, grind =] theorem compAntitoneCLM_apply (φ : β → α) (hφ : Antitone φ)
    (f : BoundedVariationFun α E) (y : β) : compAntitoneCLM φ hφ f y = f (φ y) := (rfl)

/-- `compAntitoneCLM φ hφ` has operator norm at most `1`. -/
theorem norm_compAntitoneCLM_le (φ : β → α) (hφ : Antitone φ) :
    ‖compAntitoneCLM (E := E) φ hφ‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp] theorem compAntitoneCLM_comp (φ : β → α) (hφ : Antitone φ) (ψ : γ → β) (hψ : Antitone ψ) :
    (compAntitoneCLM (E := E) ψ hψ).comp (compAntitoneCLM φ hφ) =
      compMonotoneCLM (φ ∘ ψ) (hφ.comp hψ) := by ext f z; simp

@[simp] theorem compMonotoneCLM_comp_compAntitoneCLM (φ : β → α) (hφ : Antitone φ) (ψ : γ → β)
    (hψ : Monotone ψ) :
    (compMonotoneCLM (E := E) ψ hψ).comp (compAntitoneCLM φ hφ) =
      compAntitoneCLM (φ ∘ ψ) (hφ.comp_monotone hψ) := by ext f z; simp

@[simp] theorem compAntitoneCLM_comp_compMonotoneCLM (φ : β → α) (hφ : Monotone φ) (ψ : γ → β)
    (hψ : Antitone ψ) :
    (compAntitoneCLM (E := E) ψ hψ).comp (compMonotoneCLM φ hφ) =
      compAntitoneCLM (φ ∘ ψ) (hφ.comp_antitone hψ) := by ext f z; simp

/-- Covariant postcomposition `f ↦ T ∘ f` with a continuous linear map `T : E →L[ℝ] F`, of operator
norm at most `‖T‖`. -/
def postcompCLM (T : E →L[ℝ] F) : BoundedVariationFun α E →L[ℝ] BoundedVariationFun α F :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨⇑T ∘ ⇑f, by
        exact T.lipschitzWith.comp_boundedVariationOn f.boundedVariationOn⟩
      map_add' := fun f g ↦ ext fun x ↦ T.map_add (f x) (g x)
      map_smul' := fun c f ↦ ext fun x ↦ T.map_smul c (f x) }
    ‖T‖ fun f ↦ by
      let g : BoundedVariationFun α F :=
        ⟨⇑T ∘ ⇑f, T.lipschitzWith.comp_boundedVariationOn f.boundedVariationOn⟩
      change ‖g‖ ≤ ‖T‖ * ‖f‖; rw [norm_def, norm_def, mul_add]
      have hsup : g.supNorm ≤ ‖T‖ * f.supNorm :=
        (supNorm_le_iff (mul_nonneg (norm_nonneg T) f.supNorm_nonneg)).mpr fun x ↦
          (T.le_opNorm (f x)).trans
            (mul_le_mul_of_nonneg_left (f.norm_apply_le_supNorm x) (norm_nonneg T))
      have hev : eVariationOn (⇑T ∘ ⇑f) univ ≤ ‖T‖₊ * eVariationOn f univ :=
        T.lipschitzWith.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ f _)
      have hvar : g.variation ≤ ‖T‖ * f.variation := by
        have htr := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.coe_ne_top f.boundedVariationOn) hev
        rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnNorm] at htr
      exact add_le_add hsup hvar

@[simp, grind =] theorem postcompCLM_apply (T : E →L[ℝ] F) (f : BoundedVariationFun α E) (x : α) :
    postcompCLM T f x = T (f x) := (rfl)

/-- `postcompCLM T` has operator norm at most `‖T‖` (with equality when `α` is nonempty). -/
theorem norm_postcompCLM_le (T : E →L[ℝ] F) : ‖postcompCLM (α := α) T‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _

/-- On a nonempty domain, `postcompCLM T` has exact operator norm `‖T‖`. -/
@[simp] theorem norm_postcompCLM [Nonempty α] (T : E →L[ℝ] F) : ‖postcompCLM (α := α) T‖ = ‖T‖ := by
  refine le_antisymm (norm_postcompCLM_le T) (ContinuousLinearMap.opNorm_le_bound T
    (norm_nonneg (postcompCLM (α := α) T)) fun v ↦ ?_)
  have hconst : postcompCLM (α := α) T (const v) = const (T v) := ext fun _ ↦ rfl
  simpa only [hconst, norm_const] using (postcompCLM (α := α) T).le_opNorm (const v)

@[simp] theorem postcompCLM_id :
    postcompCLM (α := α) (ContinuousLinearMap.id ℝ E) =
      ContinuousLinearMap.id ℝ (BoundedVariationFun α E) := by ext f x; simp

@[simp] theorem postcompCLM_comp (S : F →L[ℝ] G) (T : E →L[ℝ] F) :
    (postcompCLM (α := α) S).comp (postcompCLM T) = postcompCLM (S.comp T) := by ext f x; simp

/-- A continuous linear equivalence `T : E ≃L[ℝ] F` induces a continuous linear equivalence
`BoundedVariationFun α E ≃L[ℝ] BoundedVariationFun α F` by postcomposition. -/
def postcompCLE (T : E ≃L[ℝ] F) : BoundedVariationFun α E ≃L[ℝ] BoundedVariationFun α F :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (postcompCLM (α := α) (T : E →L[ℝ] F)) (postcompCLM (α := α) (T.symm : F →L[ℝ] E))
    (by ext g x; simp) (by ext f x; simp)

/-- Defining formula relating `postcompCLE T` to `postcompCLM (T : E →L[ℝ] F)`. -/
theorem postcompCLE_def (T : E ≃L[ℝ] F) (f : BoundedVariationFun α E) :
    postcompCLE T f = postcompCLM (T : E →L[ℝ] F) f := (rfl)

@[simp, grind =] theorem postcompCLE_apply (T : E ≃L[ℝ] F) (f : BoundedVariationFun α E) (x : α) :
    postcompCLE T f x = T (f x) := (rfl)

@[simp, grind =] theorem postcompCLE_symm_apply (T : E ≃L[ℝ] F) (g : BoundedVariationFun α F)
    (x : α) : (postcompCLE T).symm g x = T.symm (g x) := (rfl)

/-- The inverse of `postcompCLE T` is `postcompCLE T.symm`. -/
theorem postcompCLE_symm (T : E ≃L[ℝ] F) :
    (postcompCLE (α := α) T).symm = postcompCLE T.symm := by ext g x; simp

@[simp] theorem postcompCLE_refl :
    postcompCLE (α := α) (ContinuousLinearEquiv.refl ℝ E) =
      ContinuousLinearEquiv.refl ℝ (BoundedVariationFun α E) := by ext f x; simp

@[simp] theorem postcompCLE_trans (T : E ≃L[ℝ] F) (S : F ≃L[ℝ] G) :
    postcompCLE (α := α) (T.trans S) = (postcompCLE T).trans (postcompCLE S) := by ext f x; simp

/-- A linear isometric equivalence `U : E ≃ₗᵢ[ℝ] F` induces a linear isometric equivalence
`BoundedVariationFun α E ≃ₗᵢ[ℝ] BoundedVariationFun α F` by postcomposition. -/
def postcompLIE (U : E ≃ₗᵢ[ℝ] F) : BoundedVariationFun α E ≃ₗᵢ[ℝ] BoundedVariationFun α F :=
  LinearIsometryEquiv.mk (postcompCLE (α := α) U.toContinuousLinearEquiv).toLinearEquiv fun f ↦ by
    change ‖postcompCLE (α := α) U.toContinuousLinearEquiv f‖ = ‖f‖
    rw [norm_def, norm_def]; congr 1
    · simp only [supNorm_def, postcompCLE_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        U.norm_map]
    · rw [variation_def, variation_def]
      have hfun : ⇑(postcompCLE (α := α) U.toContinuousLinearEquiv f) = ⇑U ∘ ⇑f := rfl
      rw [hfun, eVariationOn.comp_eq_of_edist_eq (fun x _ y _ ↦ U.isometry.edist_eq (f x) (f y))]

/-- Defining formula relating `postcompLIE U` to `postcompCLE U.toContinuousLinearEquiv`. -/
theorem postcompLIE_def (U : E ≃ₗᵢ[ℝ] F) (f : BoundedVariationFun α E) :
    postcompLIE U f = postcompCLE U.toContinuousLinearEquiv f := (rfl)

@[simp, grind =] theorem postcompLIE_apply (U : E ≃ₗᵢ[ℝ] F) (f : BoundedVariationFun α E) (x : α) :
    postcompLIE U f x = U (f x) := (rfl)

@[simp, grind =] theorem postcompLIE_symm_apply (U : E ≃ₗᵢ[ℝ] F) (g : BoundedVariationFun α F)
    (x : α) : (postcompLIE U).symm g x = U.symm (g x) := (rfl)

/-- The inverse of `postcompLIE U` is `postcompLIE U.symm`. -/
theorem postcompLIE_symm (U : E ≃ₗᵢ[ℝ] F) :
    (postcompLIE (α := α) U).symm = postcompLIE U.symm := by ext g x; simp

@[simp] theorem postcompLIE_refl :
    postcompLIE (α := α) (LinearIsometryEquiv.refl ℝ E) =
      LinearIsometryEquiv.refl ℝ (BoundedVariationFun α E) := by
  ext f x; rw [postcompLIE_apply]; rfl

@[simp] theorem postcompLIE_trans (U : E ≃ₗᵢ[ℝ] F) (V : F ≃ₗᵢ[ℝ] G) :
    postcompLIE (α := α) (U.trans V) = (postcompLIE U).trans (postcompLIE V) := by ext f x; simp

end Functoriality

end BoundedVariationFun

end
