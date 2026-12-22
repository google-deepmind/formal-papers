module

public import PaperLib.NumericalAnalysis.IntervalArithmetic.RealInterval

/-!
# Complex Rectangular and Midpoint-Radius Disc Interval Arithmetic

Canonical models of complex interval arithmetic enclosing `ℂ`:

1. **Complex rectangular intervals (`ComplexRectInterval`)**: axis-aligned boxes
   `re × im ⊆ ℂ` over `RealInterval`, with embeddings of points (`singleton`) and real
   intervals (`ofRealInterval`), component projections (`rePart`, `imPart`), and sound interval
   operations (`add`, `neg`, `sub`, `conj`, `mul`, `smulReal`).
2. **Complex midpoint-radius disc intervals (`ComplexDiscInterval`)**: closed Euclidean discs
   `{z ∈ ℂ : ‖z - mid‖ ≤ rad}` with `0 ≤ rad` (Rump's midpoint-radius arithmetic), with
   embeddings (`singleton`, `ofRealInterval`), component projections (`rePart`, `imPart`),
   operations (`add`, `neg`, `sub`, `conj`, `mul`), and mutual enclosure bridges
   (`ComplexRectInterval.toComplexDisc`, `ComplexDiscInterval.toComplexRect`).
3. **Computable rational complex rectangles (`RatComplexRect`)**: axis-aligned rectangles over
   `RatInterval` supporting kernel-reducible arithmetic (`by decide`) and lifting via
   `toComplexRectInterval`.

## Main declarations

- `NumericalAnalysis.ComplexRectInterval`, `NumericalAnalysis.ComplexRectInterval.mem`,
  `NumericalAnalysis.ComplexRectInterval.nonempty`,
  `NumericalAnalysis.ComplexRectInterval.exists_not_mem`,
  `NumericalAnalysis.ComplexRectInterval.instNontrivial`,
  `NumericalAnalysis.ComplexRectInterval.mem_of_le`,
  `NumericalAnalysis.ComplexRectInterval.singleton`,
  `NumericalAnalysis.ComplexRectInterval.ofRealInterval`,
  `NumericalAnalysis.ComplexRectInterval.rePart`,
  `NumericalAnalysis.ComplexRectInterval.imPart`,
  `NumericalAnalysis.ComplexRectInterval.add`, `NumericalAnalysis.ComplexRectInterval.neg`,
  `NumericalAnalysis.ComplexRectInterval.sub`, `NumericalAnalysis.ComplexRectInterval.conj`,
  `NumericalAnalysis.ComplexRectInterval.mul`,
  `NumericalAnalysis.ComplexRectInterval.smulReal`,
  `NumericalAnalysis.ComplexRectInterval.toComplexDisc`.
- `NumericalAnalysis.ComplexDiscInterval`, `NumericalAnalysis.ComplexDiscInterval.mem`,
  `NumericalAnalysis.ComplexDiscInterval.mem_mid`,
  `NumericalAnalysis.ComplexDiscInterval.mem_closedBall_iff`,
  `NumericalAnalysis.ComplexDiscInterval.nonempty`,
  `NumericalAnalysis.ComplexDiscInterval.exists_not_mem`,
  `NumericalAnalysis.ComplexDiscInterval.instNontrivial`,
  `NumericalAnalysis.ComplexDiscInterval.mem_of_le`,
  `NumericalAnalysis.ComplexDiscInterval.singleton`,
  `NumericalAnalysis.ComplexDiscInterval.ofRealInterval`,
  `NumericalAnalysis.ComplexDiscInterval.rePart`,
  `NumericalAnalysis.ComplexDiscInterval.imPart`,
  `NumericalAnalysis.ComplexDiscInterval.add`, `NumericalAnalysis.ComplexDiscInterval.neg`,
  `NumericalAnalysis.ComplexDiscInterval.sub`, `NumericalAnalysis.ComplexDiscInterval.conj`,
  `NumericalAnalysis.ComplexDiscInterval.mul`,
  `NumericalAnalysis.ComplexDiscInterval.toComplexRect`.
- `NumericalAnalysis.RatComplexRect`, `NumericalAnalysis.RatComplexRect.mem`,
  `NumericalAnalysis.RatComplexRect.nonempty`,
  `NumericalAnalysis.RatComplexRect.exists_not_mem`,
  `NumericalAnalysis.RatComplexRect.instNontrivial`,
  `NumericalAnalysis.RatComplexRect.mem_of_le`,
  `NumericalAnalysis.RatComplexRect.singleton`,
  `NumericalAnalysis.RatComplexRect.ofRatInterval`,
  `NumericalAnalysis.RatComplexRect.rePart`, `NumericalAnalysis.RatComplexRect.imPart`,
  `NumericalAnalysis.RatComplexRect.add`, `NumericalAnalysis.RatComplexRect.neg`,
  `NumericalAnalysis.RatComplexRect.sub`, `NumericalAnalysis.RatComplexRect.conj`,
  `NumericalAnalysis.RatComplexRect.mul`,
  `NumericalAnalysis.RatComplexRect.toComplexRectInterval`.

## References

* Jared L. Aurentz, Behnam Hashemi, *The Laurent-Horner method for validated evaluation of
  Chebyshev expansions*, arXiv:2409.14952 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace NumericalAnalysis

noncomputable section

/-! ### Part A: Complex rectangular intervals (`ComplexRectInterval`) -/

/-- A nonempty axis-aligned complex rectangular interval `re × im ⊆ ℂ`. -/
@[ext]
structure ComplexRectInterval where
  /-- Closed interval enclosing the real part. -/
  re : RealInterval
  /-- Closed interval enclosing the imaginary part. -/
  im : RealInterval

namespace ComplexRectInterval

/-- Membership predicate: `z ∈ ℂ` belongs to `Z` iff `z.re ∈ Z.re` and `z.im ∈ Z.im`. -/
def mem (Z : ComplexRectInterval) (z : ℂ) : Prop := Z.re.mem z.re ∧ Z.im.mem z.im

/-- Definitional characterization of complex rectangular interval membership. -/
theorem mem_def (Z : ComplexRectInterval) (z : ℂ) :
    Z.mem z ↔ Z.re.mem z.re ∧ Z.im.mem z.im := Iff.rfl

/-- Simplification of membership for a constructor application `ComplexRectInterval.mk`. -/
@[simp, grind =]
lemma mem_mk (re im : RealInterval) (z : ℂ) :
    (ComplexRectInterval.mk re im).mem z ↔ re.mem z.re ∧ im.mem z.im := Iff.rfl

/-- Real-part membership extracted from complex rectangular membership. -/
theorem mem_re {Z : ComplexRectInterval} {z : ℂ} (hz : Z.mem z) : Z.re.mem z.re := hz.1

/-- Imaginary-part membership extracted from complex rectangular membership. -/
theorem mem_im {Z : ComplexRectInterval} {z : ℂ} (hz : Z.mem z) : Z.im.mem z.im := hz.2

/-- Non-vacuity: every complex rectangular interval encloses at least one complex number. -/
theorem nonempty (Z : ComplexRectInterval) : ∃ z : ℂ, Z.mem z :=
  ⟨⟨Z.re.lo, Z.im.lo⟩, Z.re.mem_lo, Z.im.mem_lo⟩

/-- Negative membership witness: every complex rectangular interval excludes some complex number. -/
theorem exists_not_mem (Z : ComplexRectInterval) : ∃ z : ℂ, ¬ Z.mem z := by
  obtain ⟨x, hx⟩ := Z.re.exists_not_mem
  exact ⟨⟨x, Z.im.lo⟩, fun h ↦ hx h.1⟩

/-- Degenerate singleton rectangular interval `[z.re, z.re] × [z.im, z.im]`. -/
def singleton (z : ℂ) : ComplexRectInterval :=
  ⟨RealInterval.singleton z.re, RealInterval.singleton z.im⟩

/-- Real-part interval of `singleton z`. -/
@[simp]
lemma singleton_re (z : ℂ) : (singleton z).re = RealInterval.singleton z.re := rfl

/-- Imaginary-part interval of `singleton z`. -/
@[simp]
lemma singleton_im (z : ℂ) : (singleton z).im = RealInterval.singleton z.im := rfl

/-- Membership in a singleton rectangle `singleton z` is equality `w = z`. -/
@[simp]
theorem mem_singleton (z w : ℂ) : (singleton z).mem w ↔ w = z := by
  rw [mem_def, singleton_re, singleton_im, RealInterval.mem_singleton, RealInterval.mem_singleton,
    ← Complex.ext_iff]

/-- `ComplexRectInterval` is nontrivial, witnessed by `singleton 0 ≠ singleton 1`. -/
instance instNontrivial : Nontrivial ComplexRectInterval :=
  ⟨⟨singleton 0, singleton 1, fun h ↦ by
    have hlo := congrArg (fun Z ↦ Z.re.lo) h
    simp at hlo⟩⟩

/-- Interval widening: componentwise endpoint containment implies rectangular enclosure. -/
theorem mem_of_le {Z W : ComplexRectInterval} {z : ℂ}
    (hreLo : W.re.lo ≤ Z.re.lo) (hreHi : Z.re.hi ≤ W.re.hi)
    (himLo : W.im.lo ≤ Z.im.lo) (himHi : Z.im.hi ≤ W.im.hi)
    (hz : Z.mem z) : W.mem z :=
  ⟨RealInterval.mem_of_le hreLo hreHi hz.1, RealInterval.mem_of_le himLo himHi hz.2⟩

/-- Embedding of a real interval `I` into `ComplexRectInterval` as `I × [0, 0]`. -/
def ofRealInterval (I : RealInterval) : ComplexRectInterval := ⟨I, RealInterval.singleton 0⟩

/-- Real-part interval of `ofRealInterval I`. -/
@[simp]
lemma ofRealInterval_re (I : RealInterval) : (ofRealInterval I).re = I := rfl

/-- Imaginary-part interval of `ofRealInterval I`. -/
@[simp]
lemma ofRealInterval_im (I : RealInterval) :
    (ofRealInterval I).im = RealInterval.singleton 0 := rfl

/-- Soundness of embedding a real interval `I` into `ComplexRectInterval`. -/
theorem mem_ofRealInterval {I : RealInterval} {x : ℝ} (hx : I.mem x) :
    (ofRealInterval I).mem (x : ℂ) := by
  rw [mem_def, ofRealInterval_re, ofRealInterval_im, Complex.ofReal_re, Complex.ofReal_im,
    RealInterval.mem_singleton]
  exact ⟨hx, rfl⟩

/-- Characterization of complex membership in `ofRealInterval I`. -/
theorem mem_ofRealInterval_iff (I : RealInterval) (z : ℂ) :
    (ofRealInterval I).mem z ↔ I.mem z.re ∧ z.im = 0 := by
  rw [mem_def, ofRealInterval_re, ofRealInterval_im, RealInterval.mem_singleton]

/-- Real-part projection of a complex rectangular interval. -/
def rePart (Z : ComplexRectInterval) : RealInterval := Z.re

/-- Imaginary-part projection of a complex rectangular interval. -/
def imPart (Z : ComplexRectInterval) : RealInterval := Z.im

/-- Simplification of `Z.rePart` to `Z.re`. -/
@[simp]
lemma rePart_eq (Z : ComplexRectInterval) : Z.rePart = Z.re := rfl

/-- Simplification of `Z.imPart` to `Z.im`. -/
@[simp]
lemma imPart_eq (Z : ComplexRectInterval) : Z.imPart = Z.im := rfl

/-- Soundness of the real-part projection on `ComplexRectInterval`. -/
theorem mem_rePart {Z : ComplexRectInterval} {z : ℂ} (hz : Z.mem z) : Z.rePart.mem z.re := hz.1

/-- Soundness of the imaginary-part projection on `ComplexRectInterval`. -/
theorem mem_imPart {Z : ComplexRectInterval} {z : ℂ} (hz : Z.mem z) : Z.imPart.mem z.im := hz.2

/-- Componentwise addition of complex rectangular intervals. -/
def add (Z W : ComplexRectInterval) : ComplexRectInterval := ⟨Z.re.add W.re, Z.im.add W.im⟩

/-- Real-part interval of `Z.add W`. -/
@[simp]
lemma add_re (Z W : ComplexRectInterval) : (Z.add W).re = Z.re.add W.re := rfl

/-- Imaginary-part interval of `Z.add W`. -/
@[simp]
lemma add_im (Z W : ComplexRectInterval) : (Z.add W).im = Z.im.add W.im := rfl

/-- Soundness of complex rectangular addition. -/
theorem mem_add {Z W : ComplexRectInterval} {z w : ℂ} (hz : Z.mem z) (hw : W.mem w) :
    (Z.add W).mem (z + w) := by
  rw [mem_def, add_re, add_im, Complex.add_re, Complex.add_im]
  exact ⟨RealInterval.mem_add hz.1 hw.1, RealInterval.mem_add hz.2 hw.2⟩

/-- Componentwise negation of a complex rectangular interval. -/
def neg (Z : ComplexRectInterval) : ComplexRectInterval := ⟨Z.re.neg, Z.im.neg⟩

/-- Real-part interval of `Z.neg`. -/
@[simp]
lemma neg_re (Z : ComplexRectInterval) : Z.neg.re = Z.re.neg := rfl

/-- Imaginary-part interval of `Z.neg`. -/
@[simp]
lemma neg_im (Z : ComplexRectInterval) : Z.neg.im = Z.im.neg := rfl

/-- Double negation on `ComplexRectInterval` is the identity. -/
@[simp]
theorem neg_neg (Z : ComplexRectInterval) : Z.neg.neg = Z := by
  ext <;> simp

/-- Soundness of complex rectangular negation. -/
theorem mem_neg {Z : ComplexRectInterval} {z : ℂ} (hz : Z.mem z) : Z.neg.mem (-z) := by
  rw [mem_def, neg_re, neg_im, Complex.neg_re, Complex.neg_im]
  exact ⟨RealInterval.mem_neg hz.1, RealInterval.mem_neg hz.2⟩

/-- Componentwise subtraction of complex rectangular intervals. -/
def sub (Z W : ComplexRectInterval) : ComplexRectInterval := ⟨Z.re.sub W.re, Z.im.sub W.im⟩

/-- Real-part interval of `Z.sub W`. -/
@[simp]
lemma sub_re (Z W : ComplexRectInterval) : (Z.sub W).re = Z.re.sub W.re := rfl

/-- Imaginary-part interval of `Z.sub W`. -/
@[simp]
lemma sub_im (Z W : ComplexRectInterval) : (Z.sub W).im = Z.im.sub W.im := rfl

/-- Soundness of complex rectangular subtraction. -/
theorem mem_sub {Z W : ComplexRectInterval} {z w : ℂ} (hz : Z.mem z) (hw : W.mem w) :
    (Z.sub W).mem (z - w) := by
  rw [mem_def, sub_re, sub_im, Complex.sub_re, Complex.sub_im]
  exact ⟨RealInterval.mem_sub hz.1 hw.1, RealInterval.mem_sub hz.2 hw.2⟩

/-- Complex conjugation of a complex rectangular interval: `(re, -im)`. -/
def conj (Z : ComplexRectInterval) : ComplexRectInterval := ⟨Z.re, Z.im.neg⟩

/-- Real-part interval of `Z.conj`. -/
@[simp]
lemma conj_re (Z : ComplexRectInterval) : Z.conj.re = Z.re := rfl

/-- Imaginary-part interval of `Z.conj`. -/
@[simp]
lemma conj_im (Z : ComplexRectInterval) : Z.conj.im = Z.im.neg := rfl

/-- Double conjugation on `ComplexRectInterval` is the identity. -/
@[simp]
theorem conj_conj (Z : ComplexRectInterval) : Z.conj.conj = Z := by
  ext <;> simp

/-- Soundness of complex rectangular conjugation. -/
theorem mem_conj {Z : ComplexRectInterval} {z : ℂ} (hz : Z.mem z) :
    Z.conj.mem (starRingEnd ℂ z) := by
  rw [mem_def, conj_re, conj_im, Complex.conj_re, Complex.conj_im]
  exact ⟨hz.1, RealInterval.mem_neg hz.2⟩

/-- Multiplication of complex rectangular intervals via Cartesian components. -/
def mul (Z W : ComplexRectInterval) : ComplexRectInterval :=
  ⟨(Z.re.mul W.re).sub (Z.im.mul W.im), (Z.re.mul W.im).add (Z.im.mul W.re)⟩

/-- Real-part interval of `Z.mul W`. -/
@[simp]
lemma mul_re (Z W : ComplexRectInterval) : (Z.mul W).re = (Z.re.mul W.re).sub (Z.im.mul W.im) :=
  rfl

/-- Imaginary-part interval of `Z.mul W`. -/
@[simp]
lemma mul_im (Z W : ComplexRectInterval) : (Z.mul W).im = (Z.re.mul W.im).add (Z.im.mul W.re) :=
  rfl

/-- Soundness of complex rectangular multiplication. -/
theorem mem_mul {Z W : ComplexRectInterval} {z w : ℂ} (hz : Z.mem z) (hw : W.mem w) :
    (Z.mul W).mem (z * w) := by
  rw [mem_def, mul_re, mul_im, Complex.mul_re, Complex.mul_im]
  exact ⟨RealInterval.mem_sub (RealInterval.mem_mul hz.1 hw.1) (RealInterval.mem_mul hz.2 hw.2),
    RealInterval.mem_add (RealInterval.mem_mul hz.1 hw.2) (RealInterval.mem_mul hz.2 hw.1)⟩

/-- Real-interval scalar multiplication `I • Z` on `ComplexRectInterval`. -/
def smulReal (I : RealInterval) (Z : ComplexRectInterval) : ComplexRectInterval :=
  ⟨I.mul Z.re, I.mul Z.im⟩

/-- Real-part interval of `smulReal I Z`. -/
@[simp]
lemma smulReal_re (I : RealInterval) (Z : ComplexRectInterval) :
    (smulReal I Z).re = I.mul Z.re := rfl

/-- Imaginary-part interval of `smulReal I Z`. -/
@[simp]
lemma smulReal_im (I : RealInterval) (Z : ComplexRectInterval) :
    (smulReal I Z).im = I.mul Z.im := rfl

/-- Soundness of real-interval scalar multiplication on `ComplexRectInterval`. -/
theorem mem_smulReal {I : RealInterval} {Z : ComplexRectInterval} {c : ℝ} {z : ℂ}
    (hc : I.mem c) (hz : Z.mem z) : (smulReal I Z).mem (c • z) := by
  rw [mem_def, smulReal_re, smulReal_im, Complex.smul_re, Complex.smul_im]
  exact ⟨RealInterval.mem_mul hc hz.1, RealInterval.mem_mul hc hz.2⟩

/-- Soundness of `smulReal` written as multiplication by a coerced real `(c : ℂ) * z`. -/
theorem mem_smulReal_ofReal_mul {I : RealInterval} {Z : ComplexRectInterval} {c : ℝ} {z : ℂ}
    (hc : I.mem c) (hz : Z.mem z) : (smulReal I Z).mem ((c : ℂ) * z) := by
  rw [← Complex.real_smul]
  exact mem_smulReal hc hz

end ComplexRectInterval

/-! ### Part B: Complex midpoint-radius disc intervals (`ComplexDiscInterval`) -/

/-- A nonempty closed Euclidean disc `{z ∈ ℂ : ‖z - mid‖ ≤ rad}` with `0 ≤ rad`. -/
@[ext]
structure ComplexDiscInterval where
  /-- Complex center (midpoint) of the disc. -/
  mid : ℂ
  /-- Nonnegative radius of the disc. -/
  rad : ℝ
  /-- Radius nonnegativity invariant `0 ≤ rad`. -/
  rad_nonneg : 0 ≤ rad

namespace ComplexDiscInterval

/-- Membership predicate: `z ∈ ℂ` lies in the closed disc `‖z - Z.mid‖ ≤ Z.rad`. -/
def mem (Z : ComplexDiscInterval) (z : ℂ) : Prop := ‖z - Z.mid‖ ≤ Z.rad

/-- Definitional characterization of complex disc membership. -/
theorem mem_def (Z : ComplexDiscInterval) (z : ℂ) : Z.mem z ↔ ‖z - Z.mid‖ ≤ Z.rad := Iff.rfl

/-- Simplification of membership for a constructor application `ComplexDiscInterval.mk`. -/
@[simp, grind =]
lemma mem_mk (mid : ℂ) (rad : ℝ) (h : 0 ≤ rad) (z : ℂ) :
    (ComplexDiscInterval.mk mid rad h).mem z ↔ ‖z - mid‖ ≤ rad := Iff.rfl

/-- Every complex disc encloses its midpoint. -/
theorem mem_mid (Z : ComplexDiscInterval) : Z.mem Z.mid := by
  rw [mem_def, sub_self, norm_zero]
  exact Z.rad_nonneg

/-- Equivalence between `Z.mem z` and membership in `Metric.closedBall Z.mid Z.rad`. -/
theorem mem_closedBall_iff (Z : ComplexDiscInterval) (z : ℂ) :
    Z.mem z ↔ z ∈ Metric.closedBall Z.mid Z.rad := by
  rw [mem_def, Metric.mem_closedBall, dist_eq_norm]

/-- Non-vacuity: every complex disc interval encloses at least one complex number. -/
theorem nonempty (Z : ComplexDiscInterval) : ∃ z : ℂ, Z.mem z := ⟨Z.mid, Z.mem_mid⟩

/-- Negative membership witness: every complex disc interval excludes some complex number. -/
theorem exists_not_mem (Z : ComplexDiscInterval) : ∃ z : ℂ, ¬ Z.mem z := by
  refine ⟨Z.mid + ((Z.rad + 1 : ℝ) : ℂ), fun h ↦ ?_⟩
  rw [mem_def, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [Z.rad_nonneg])] at h
  linarith

/-- Degenerate singleton disc `{z}` with center `z` and radius `0`. -/
def singleton (z : ℂ) : ComplexDiscInterval := ⟨z, 0, le_rfl⟩

/-- Center of `singleton z`. -/
@[simp]
lemma singleton_mid (z : ℂ) : (singleton z).mid = z := rfl

/-- Radius of `singleton z`. -/
@[simp]
lemma singleton_rad (z : ℂ) : (singleton z).rad = 0 := rfl

/-- Membership in a singleton disc `singleton z` is equality `w = z`. -/
@[simp]
theorem mem_singleton (z w : ℂ) : (singleton z).mem w ↔ w = z := by
  rw [mem_def, singleton_mid, singleton_rad, norm_le_zero_iff, sub_eq_zero]

/-- `ComplexDiscInterval` is nontrivial, witnessed by `singleton 0 ≠ singleton 1`. -/
instance instNontrivial : Nontrivial ComplexDiscInterval :=
  ⟨⟨singleton 0, singleton 1, fun h ↦ by
    have hmid := congrArg mid h
    simp at hmid⟩⟩

/-- Disc widening: `‖Z.mid - W.mid‖ + Z.rad ≤ W.rad` implies `Z` is enclosed in `W`. -/
theorem mem_of_le {Z W : ComplexDiscInterval} {z : ℂ}
    (h : ‖Z.mid - W.mid‖ + Z.rad ≤ W.rad) (hz : Z.mem z) : W.mem z := by
  rw [mem_def] at hz ⊢
  calc
    ‖z - W.mid‖ = ‖(z - Z.mid) + (Z.mid - W.mid)‖ := by ring_nf
    _ ≤ ‖z - Z.mid‖ + ‖Z.mid - W.mid‖ := norm_add_le _ _
    _ ≤ Z.rad + ‖Z.mid - W.mid‖ := add_le_add_left hz _
    _ ≤ W.rad := by linarith

/-- Embedding of a real interval `I` into `ComplexDiscInterval` with center `I.mid` and radius
`I.rad`. -/
def ofRealInterval (I : RealInterval) : ComplexDiscInterval :=
  ⟨(I.mid : ℂ), I.rad, I.rad_nonneg⟩

/-- Center of `ofRealInterval I`. -/
@[simp]
lemma ofRealInterval_mid (I : RealInterval) : (ofRealInterval I).mid = (I.mid : ℂ) := rfl

/-- Radius of `ofRealInterval I`. -/
@[simp]
lemma ofRealInterval_rad (I : RealInterval) : (ofRealInterval I).rad = I.rad := rfl

/-- Characterization of real-number membership in `ofRealInterval I`. -/
theorem mem_ofRealInterval_iff (I : RealInterval) (x : ℝ) :
    (ofRealInterval I).mem (x : ℂ) ↔ I.mem x := by
  rw [mem_def, ofRealInterval_mid, ofRealInterval_rad, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, ← RealInterval.mem_iff_abs_sub_mid_le_rad]

/-- Soundness of embedding a real interval `I` into `ComplexDiscInterval`. -/
theorem mem_ofRealInterval {I : RealInterval} {x : ℝ} (hx : I.mem x) :
    (ofRealInterval I).mem (x : ℂ) :=
  (mem_ofRealInterval_iff I x).mpr hx

/-- Real-part interval projection `[Z.mid.re - Z.rad, Z.mid.re + Z.rad]`. -/
def rePart (Z : ComplexDiscInterval) : RealInterval :=
  RealInterval.ofMidRad Z.mid.re Z.rad Z.rad_nonneg

/-- Lower endpoint of `Z.rePart`. -/
@[simp]
lemma rePart_lo (Z : ComplexDiscInterval) : Z.rePart.lo = Z.mid.re - Z.rad :=
  RealInterval.ofMidRad_lo _ _ _

/-- Upper endpoint of `Z.rePart`. -/
@[simp]
lemma rePart_hi (Z : ComplexDiscInterval) : Z.rePart.hi = Z.mid.re + Z.rad :=
  RealInterval.ofMidRad_hi _ _ _

/-- Midpoint of `Z.rePart`. -/
@[simp]
theorem mid_rePart (Z : ComplexDiscInterval) : Z.rePart.mid = Z.mid.re :=
  RealInterval.mid_ofMidRad _ _ _

/-- Radius of `Z.rePart`. -/
@[simp]
theorem rad_rePart (Z : ComplexDiscInterval) : Z.rePart.rad = Z.rad :=
  RealInterval.rad_ofMidRad _ _ _

/-- Soundness of the real-part projection on `ComplexDiscInterval`. -/
theorem mem_rePart {Z : ComplexDiscInterval} {z : ℂ} (hz : Z.mem z) : Z.rePart.mem z.re := by
  rw [RealInterval.mem_iff_abs_sub_mid_le_rad, mid_rePart, rad_rePart, ← Complex.sub_re]
  exact le_trans (Complex.abs_re_le_norm _) hz

/-- Imaginary-part interval projection `[Z.mid.im - Z.rad, Z.mid.im + Z.rad]`. -/
def imPart (Z : ComplexDiscInterval) : RealInterval :=
  RealInterval.ofMidRad Z.mid.im Z.rad Z.rad_nonneg

/-- Lower endpoint of `Z.imPart`. -/
@[simp]
lemma imPart_lo (Z : ComplexDiscInterval) : Z.imPart.lo = Z.mid.im - Z.rad :=
  RealInterval.ofMidRad_lo _ _ _

/-- Upper endpoint of `Z.imPart`. -/
@[simp]
lemma imPart_hi (Z : ComplexDiscInterval) : Z.imPart.hi = Z.mid.im + Z.rad :=
  RealInterval.ofMidRad_hi _ _ _

/-- Midpoint of `Z.imPart`. -/
@[simp]
theorem mid_imPart (Z : ComplexDiscInterval) : Z.imPart.mid = Z.mid.im :=
  RealInterval.mid_ofMidRad _ _ _

/-- Radius of `Z.imPart`. -/
@[simp]
theorem rad_imPart (Z : ComplexDiscInterval) : Z.imPart.rad = Z.rad :=
  RealInterval.rad_ofMidRad _ _ _

/-- Soundness of the imaginary-part projection on `ComplexDiscInterval`. -/
theorem mem_imPart {Z : ComplexDiscInterval} {z : ℂ} (hz : Z.mem z) : Z.imPart.mem z.im := by
  rw [RealInterval.mem_iff_abs_sub_mid_le_rad, mid_imPart, rad_imPart, ← Complex.sub_im]
  exact le_trans (Complex.abs_im_le_norm _) hz

/-- Minkowski sum of two complex midpoint-radius discs: `⟨m₁ + m₂, r₁ + r₂⟩`. -/
def add (Z W : ComplexDiscInterval) : ComplexDiscInterval :=
  ⟨Z.mid + W.mid, Z.rad + W.rad, add_nonneg Z.rad_nonneg W.rad_nonneg⟩

/-- Midpoint of `Z.add W`. -/
@[simp]
lemma add_mid (Z W : ComplexDiscInterval) : (Z.add W).mid = Z.mid + W.mid := rfl

/-- Radius of `Z.add W`. -/
@[simp]
lemma add_rad (Z W : ComplexDiscInterval) : (Z.add W).rad = Z.rad + W.rad := rfl

/-- Soundness of complex disc addition. -/
theorem mem_add {Z W : ComplexDiscInterval} {z w : ℂ} (hz : Z.mem z) (hw : W.mem w) :
    (Z.add W).mem (z + w) := by
  rw [mem_def, add_mid, add_rad]
  calc
    ‖(z + w) - (Z.mid + W.mid)‖ = ‖(z - Z.mid) + (w - W.mid)‖ := by ring_nf
    _ ≤ ‖z - Z.mid‖ + ‖w - W.mid‖ := norm_add_le _ _
    _ ≤ Z.rad + W.rad := add_le_add hz hw

/-- Negation of a complex midpoint-radius disc: `⟨-m, r⟩`. -/
def neg (Z : ComplexDiscInterval) : ComplexDiscInterval := ⟨-Z.mid, Z.rad, Z.rad_nonneg⟩

/-- Midpoint of `Z.neg`. -/
@[simp]
lemma neg_mid (Z : ComplexDiscInterval) : Z.neg.mid = -Z.mid := rfl

/-- Radius of `Z.neg`. -/
@[simp]
lemma neg_rad (Z : ComplexDiscInterval) : Z.neg.rad = Z.rad := rfl

/-- Double negation on `ComplexDiscInterval` is the identity. -/
@[simp]
theorem neg_neg (Z : ComplexDiscInterval) : Z.neg.neg = Z := by
  ext <;> simp

/-- Soundness of complex disc negation. -/
theorem mem_neg {Z : ComplexDiscInterval} {z : ℂ} (hz : Z.mem z) : Z.neg.mem (-z) := by
  rw [mem_def, neg_mid, neg_rad]
  calc
    ‖-z - (-Z.mid)‖ = ‖-(z - Z.mid)‖ := by ring_nf
    _ = ‖z - Z.mid‖ := norm_neg _
    _ ≤ Z.rad := hz

/-- Subtraction of two complex midpoint-radius discs: `⟨m₁ - m₂, r₁ + r₂⟩`. -/
def sub (Z W : ComplexDiscInterval) : ComplexDiscInterval :=
  ⟨Z.mid - W.mid, Z.rad + W.rad, add_nonneg Z.rad_nonneg W.rad_nonneg⟩

/-- Midpoint of `Z.sub W`. -/
@[simp]
lemma sub_mid (Z W : ComplexDiscInterval) : (Z.sub W).mid = Z.mid - W.mid := rfl

/-- Radius of `Z.sub W`. -/
@[simp]
lemma sub_rad (Z W : ComplexDiscInterval) : (Z.sub W).rad = Z.rad + W.rad := rfl

/-- Soundness of complex disc subtraction. -/
theorem mem_sub {Z W : ComplexDiscInterval} {z w : ℂ} (hz : Z.mem z) (hw : W.mem w) :
    (Z.sub W).mem (z - w) := by
  rw [mem_def, sub_mid, sub_rad]
  calc
    ‖(z - w) - (Z.mid - W.mid)‖ = ‖(z - Z.mid) - (w - W.mid)‖ := by ring_nf
    _ ≤ ‖z - Z.mid‖ + ‖w - W.mid‖ := norm_sub_le _ _
    _ ≤ Z.rad + W.rad := add_le_add hz hw

/-- Complex conjugation of a midpoint-radius disc: `⟨starRingEnd ℂ m, r⟩`. -/
def conj (Z : ComplexDiscInterval) : ComplexDiscInterval :=
  ⟨starRingEnd ℂ Z.mid, Z.rad, Z.rad_nonneg⟩

/-- Midpoint of `Z.conj`. -/
@[simp]
lemma conj_mid (Z : ComplexDiscInterval) : Z.conj.mid = starRingEnd ℂ Z.mid := rfl

/-- Radius of `Z.conj`. -/
@[simp]
lemma conj_rad (Z : ComplexDiscInterval) : Z.conj.rad = Z.rad := rfl

/-- Double conjugation on `ComplexDiscInterval` is the identity. -/
@[simp]
theorem conj_conj (Z : ComplexDiscInterval) : Z.conj.conj = Z := by
  ext <;> simp

/-- Soundness of complex disc conjugation. -/
theorem mem_conj {Z : ComplexDiscInterval} {z : ℂ} (hz : Z.mem z) :
    Z.conj.mem (starRingEnd ℂ z) := by
  rw [mem_def, conj_mid, conj_rad, ← map_sub, Complex.norm_conj]
  exact hz

/-- Rump's midpoint-radius disc multiplication:
`⟨m₁ m₂, ‖m₁‖ r₂ + ‖m₂‖ r₁ + r₁ r₂⟩`. -/
def mul (Z W : ComplexDiscInterval) : ComplexDiscInterval :=
  ⟨Z.mid * W.mid, ‖Z.mid‖ * W.rad + ‖W.mid‖ * Z.rad + Z.rad * W.rad,
    add_nonneg
      (add_nonneg (mul_nonneg (norm_nonneg _) W.rad_nonneg)
        (mul_nonneg (norm_nonneg _) Z.rad_nonneg))
      (mul_nonneg Z.rad_nonneg W.rad_nonneg)⟩

/-- Midpoint of `Z.mul W`. -/
@[simp]
lemma mul_mid (Z W : ComplexDiscInterval) : (Z.mul W).mid = Z.mid * W.mid := rfl

/-- Radius of `Z.mul W`. -/
@[simp]
lemma mul_rad (Z W : ComplexDiscInterval) :
    (Z.mul W).rad = ‖Z.mid‖ * W.rad + ‖W.mid‖ * Z.rad + Z.rad * W.rad := rfl

/-- Soundness of Rump's complex disc multiplication. -/
theorem mem_mul {Z W : ComplexDiscInterval} {z w : ℂ} (hz : Z.mem z) (hw : W.mem w) :
    (Z.mul W).mem (z * w) := by
  rw [mem_def, mul_mid, mul_rad]
  have hid : z * w - Z.mid * W.mid =
      Z.mid * (w - W.mid) + W.mid * (z - Z.mid) + (z - Z.mid) * (w - W.mid) := by ring
  rw [hid]
  calc
    ‖Z.mid * (w - W.mid) + W.mid * (z - Z.mid) + (z - Z.mid) * (w - W.mid)‖
      ≤ ‖Z.mid * (w - W.mid) + W.mid * (z - Z.mid)‖ + ‖(z - Z.mid) * (w - W.mid)‖ :=
          norm_add_le _ _
    _ ≤ (‖Z.mid * (w - W.mid)‖ + ‖W.mid * (z - Z.mid)‖) + ‖(z - Z.mid) * (w - W.mid)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
    _ = ‖Z.mid‖ * ‖w - W.mid‖ + ‖W.mid‖ * ‖z - Z.mid‖ + ‖z - Z.mid‖ * ‖w - W.mid‖ := by
          simp only [norm_mul]
    _ ≤ ‖Z.mid‖ * W.rad + ‖W.mid‖ * Z.rad + Z.rad * W.rad := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)
          · exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
          · exact mul_le_mul hz hw (norm_nonneg _) Z.rad_nonneg

/-- Enclosing complex rectangle of a disc interval: `(Z.rePart, Z.imPart)`. -/
def toComplexRect (Z : ComplexDiscInterval) : ComplexRectInterval := ⟨Z.rePart, Z.imPart⟩

/-- Real-part interval of `Z.toComplexRect`. -/
@[simp]
lemma toComplexRect_re (Z : ComplexDiscInterval) : Z.toComplexRect.re = Z.rePart := rfl

/-- Imaginary-part interval of `Z.toComplexRect`. -/
@[simp]
lemma toComplexRect_im (Z : ComplexDiscInterval) : Z.toComplexRect.im = Z.imPart := rfl

/-- Soundness of enclosing a complex disc inside its bounding rectangle. -/
theorem mem_toComplexRect {Z : ComplexDiscInterval} {z : ℂ} (hz : Z.mem z) :
    Z.toComplexRect.mem z :=
  ⟨Z.mem_rePart hz, Z.mem_imPart hz⟩

end ComplexDiscInterval

namespace ComplexRectInterval

/-- Enclosing complex midpoint-radius disc of a complex rectangular interval. -/
def toComplexDisc (Z : ComplexRectInterval) : ComplexDiscInterval :=
  ⟨⟨Z.re.mid, Z.im.mid⟩, Real.sqrt (Z.re.rad ^ 2 + Z.im.rad ^ 2), Real.sqrt_nonneg _⟩

/-- Midpoint of `Z.toComplexDisc`. -/
@[simp]
lemma toComplexDisc_mid (Z : ComplexRectInterval) :
    Z.toComplexDisc.mid = ⟨Z.re.mid, Z.im.mid⟩ := rfl

/-- Radius of `Z.toComplexDisc`. -/
@[simp]
lemma toComplexDisc_rad (Z : ComplexRectInterval) :
    Z.toComplexDisc.rad = Real.sqrt (Z.re.rad ^ 2 + Z.im.rad ^ 2) := rfl

/-- Soundness of enclosing a complex rectangle inside its circumscribing complex disc. -/
theorem mem_toComplexDisc {Z : ComplexRectInterval} {z : ℂ} (hz : Z.mem z) :
    Z.toComplexDisc.mem z := by
  rw [ComplexDiscInterval.mem_def, toComplexDisc_mid, toComplexDisc_rad, Complex.norm_def,
    Complex.normSq_apply]
  have hre : (z - ⟨Z.re.mid, Z.im.mid⟩).re ^ 2 ≤ Z.re.rad ^ 2 := by
    rw [Complex.sub_re, ← sq_abs (z.re - Z.re.mid)]
    exact pow_le_pow_left₀ (abs_nonneg _) (RealInterval.abs_sub_mid_le_rad hz.1) 2
  have him : (z - ⟨Z.re.mid, Z.im.mid⟩).im ^ 2 ≤ Z.im.rad ^ 2 := by
    rw [Complex.sub_im, ← sq_abs (z.im - Z.im.mid)]
    exact pow_le_pow_left₀ (abs_nonneg _) (RealInterval.abs_sub_mid_le_rad hz.2) 2
  refine Real.sqrt_le_sqrt ?_
  simpa only [sq] using add_le_add hre him

end ComplexRectInterval

end

/-! ### Part C: Computable rational complex rectangles (`RatComplexRect`) -/

section

/-- Computable axis-aligned complex rectangular interval `[re.lo, re.hi] × [im.lo, im.hi]`
with rational endpoints. -/
@[ext]
structure RatComplexRect where
  /-- Rational interval enclosing the real part. -/
  re : RatInterval
  /-- Rational interval enclosing the imaginary part. -/
  im : RatInterval
  deriving DecidableEq, Repr

namespace RatComplexRect

/-- Membership predicate: `z ∈ ℂ` belongs to `Z` iff `z.re ∈ Z.re` and `z.im ∈ Z.im`. -/
def mem (Z : RatComplexRect) (z : ℂ) : Prop := Z.re.mem z.re ∧ Z.im.mem z.im

/-- Definitional characterization of rational complex rectangular membership. -/
theorem mem_def (Z : RatComplexRect) (z : ℂ) : Z.mem z ↔ Z.re.mem z.re ∧ Z.im.mem z.im :=
  Iff.rfl

/-- Simplification of membership for a constructor application `RatComplexRect.mk`. -/
@[simp, grind =]
lemma mem_mk (re im : RatInterval) (z : ℂ) :
    (RatComplexRect.mk re im).mem z ↔ re.mem z.re ∧ im.mem z.im := Iff.rfl

/-- Real-part membership extracted from rational complex rectangular membership. -/
theorem mem_re {Z : RatComplexRect} {z : ℂ} (hz : Z.mem z) : Z.re.mem z.re := hz.1

/-- Imaginary-part membership extracted from rational complex rectangular membership. -/
theorem mem_im {Z : RatComplexRect} {z : ℂ} (hz : Z.mem z) : Z.im.mem z.im := hz.2

/-- Non-vacuity: every `RatComplexRect` encloses at least one complex number. -/
theorem nonempty (Z : RatComplexRect) : ∃ z : ℂ, Z.mem z :=
  ⟨⟨(Z.re.lo : ℝ), (Z.im.lo : ℝ)⟩, Z.re.mem_lo, Z.im.mem_lo⟩

/-- Negative membership witness: every `RatComplexRect` excludes some complex number. -/
theorem exists_not_mem (Z : RatComplexRect) : ∃ z : ℂ, ¬ Z.mem z := by
  obtain ⟨x, hx⟩ := Z.re.exists_not_mem
  exact ⟨⟨x, (Z.im.lo : ℝ)⟩, fun h ↦ hx h.1⟩

/-- Degenerate singleton rational complex rectangle `[re, re] × [im, im]`. -/
def singleton (re im : ℚ) : RatComplexRect :=
  ⟨RatInterval.singleton re, RatInterval.singleton im⟩

/-- Real-part rational interval of `singleton re im`. -/
@[simp]
lemma singleton_re (re im : ℚ) : (singleton re im).re = RatInterval.singleton re := rfl

/-- Imaginary-part rational interval of `singleton re im`. -/
@[simp]
lemma singleton_im (re im : ℚ) : (singleton re im).im = RatInterval.singleton im := rfl

/-- Membership in `singleton re im` characterizes equality with `(re : ℝ) + I * (im : ℝ)`. -/
@[simp]
theorem mem_singleton (re im : ℚ) (z : ℂ) :
    (singleton re im).mem z ↔ z = ⟨(re : ℝ), (im : ℝ)⟩ := by
  rw [mem_def, singleton_re, singleton_im, RatInterval.mem_singleton, RatInterval.mem_singleton,
    Complex.ext_iff]

/-- `RatComplexRect` is nontrivial, witnessed by `singleton 0 0 ≠ singleton 1 0`. -/
instance instNontrivial : Nontrivial RatComplexRect := ⟨⟨singleton 0 0, singleton 1 0, by decide⟩⟩

/-- Interval widening for `RatComplexRect`. -/
theorem mem_of_le {Z W : RatComplexRect} {z : ℂ}
    (hreLo : W.re.lo ≤ Z.re.lo) (hreHi : Z.re.hi ≤ W.re.hi)
    (himLo : W.im.lo ≤ Z.im.lo) (himHi : Z.im.hi ≤ W.im.hi)
    (hz : Z.mem z) : W.mem z :=
  ⟨RatInterval.mem_of_le hreLo hreHi hz.1, RatInterval.mem_of_le himLo himHi hz.2⟩

/-- Embedding of a rational interval `I` into `RatComplexRect` as `I × [0, 0]`. -/
def ofRatInterval (I : RatInterval) : RatComplexRect := ⟨I, RatInterval.singleton 0⟩

/-- Real-part rational interval of `ofRatInterval I`. -/
@[simp]
lemma ofRatInterval_re (I : RatInterval) : (ofRatInterval I).re = I := rfl

/-- Imaginary-part rational interval of `ofRatInterval I`. -/
@[simp]
lemma ofRatInterval_im (I : RatInterval) : (ofRatInterval I).im = RatInterval.singleton 0 := rfl

/-- Soundness of embedding a `RatInterval` into `RatComplexRect`. -/
theorem mem_ofRatInterval {I : RatInterval} {x : ℝ} (hx : I.mem x) :
    (ofRatInterval I).mem (x : ℂ) := by
  rw [mem_def, ofRatInterval_re, ofRatInterval_im, Complex.ofReal_re, Complex.ofReal_im,
    RatInterval.mem_singleton, Rat.cast_zero]
  exact ⟨hx, rfl⟩

/-- Characterization of complex membership in `ofRatInterval I`. -/
theorem mem_ofRatInterval_iff (I : RatInterval) (z : ℂ) :
    (ofRatInterval I).mem z ↔ I.mem z.re ∧ z.im = 0 := by
  rw [mem_def, ofRatInterval_re, ofRatInterval_im, RatInterval.mem_singleton, Rat.cast_zero]

/-- Real-part projection of a `RatComplexRect`. -/
def rePart (Z : RatComplexRect) : RatInterval := Z.re

/-- Imaginary-part projection of a `RatComplexRect`. -/
def imPart (Z : RatComplexRect) : RatInterval := Z.im

/-- Simplification of `Z.rePart` to `Z.re`. -/
@[simp]
lemma rePart_eq (Z : RatComplexRect) : Z.rePart = Z.re := rfl

/-- Simplification of `Z.imPart` to `Z.im`. -/
@[simp]
lemma imPart_eq (Z : RatComplexRect) : Z.imPart = Z.im := rfl

/-- Soundness of the real-part projection on `RatComplexRect`. -/
theorem mem_rePart {Z : RatComplexRect} {z : ℂ} (hz : Z.mem z) : Z.rePart.mem z.re := hz.1

/-- Soundness of the imaginary-part projection on `RatComplexRect`. -/
theorem mem_imPart {Z : RatComplexRect} {z : ℂ} (hz : Z.mem z) : Z.imPart.mem z.im := hz.2

/-- Componentwise addition of rational complex rectangles. -/
def add (Z W : RatComplexRect) : RatComplexRect := ⟨Z.re.add W.re, Z.im.add W.im⟩

/-- Real-part rational interval of `Z.add W`. -/
@[simp]
lemma add_re (Z W : RatComplexRect) : (Z.add W).re = Z.re.add W.re := rfl

/-- Imaginary-part rational interval of `Z.add W`. -/
@[simp]
lemma add_im (Z W : RatComplexRect) : (Z.add W).im = Z.im.add W.im := rfl

/-- Soundness of rational complex rectangular addition. -/
theorem mem_add {Z W : RatComplexRect} {z w : ℂ} (hz : Z.mem z) (hw : W.mem w) :
    (Z.add W).mem (z + w) := by
  rw [mem_def, add_re, add_im, Complex.add_re, Complex.add_im]
  exact ⟨RatInterval.mem_add hz.1 hw.1, RatInterval.mem_add hz.2 hw.2⟩

/-- Componentwise negation of a rational complex rectangle. -/
def neg (Z : RatComplexRect) : RatComplexRect := ⟨Z.re.neg, Z.im.neg⟩

/-- Real-part rational interval of `Z.neg`. -/
@[simp]
lemma neg_re (Z : RatComplexRect) : Z.neg.re = Z.re.neg := rfl

/-- Imaginary-part rational interval of `Z.neg`. -/
@[simp]
lemma neg_im (Z : RatComplexRect) : Z.neg.im = Z.im.neg := rfl

/-- Double negation on `RatComplexRect` is the identity. -/
@[simp]
theorem neg_neg (Z : RatComplexRect) : Z.neg.neg = Z := by
  ext <;> simp

/-- Soundness of rational complex rectangular negation. -/
theorem mem_neg {Z : RatComplexRect} {z : ℂ} (hz : Z.mem z) : Z.neg.mem (-z) := by
  rw [mem_def, neg_re, neg_im, Complex.neg_re, Complex.neg_im]
  exact ⟨RatInterval.mem_neg hz.1, RatInterval.mem_neg hz.2⟩

/-- Componentwise subtraction of rational complex rectangles. -/
def sub (Z W : RatComplexRect) : RatComplexRect := ⟨Z.re.sub W.re, Z.im.sub W.im⟩

/-- Real-part rational interval of `Z.sub W`. -/
@[simp]
lemma sub_re (Z W : RatComplexRect) : (Z.sub W).re = Z.re.sub W.re := rfl

/-- Imaginary-part rational interval of `Z.sub W`. -/
@[simp]
lemma sub_im (Z W : RatComplexRect) : (Z.sub W).im = Z.im.sub W.im := rfl

/-- Soundness of rational complex rectangular subtraction. -/
theorem mem_sub {Z W : RatComplexRect} {z w : ℂ} (hz : Z.mem z) (hw : W.mem w) :
    (Z.sub W).mem (z - w) := by
  rw [mem_def, sub_re, sub_im, Complex.sub_re, Complex.sub_im]
  exact ⟨RatInterval.mem_sub hz.1 hw.1, RatInterval.mem_sub hz.2 hw.2⟩

/-- Complex conjugation of a rational complex rectangle: `(re, -im)`. -/
def conj (Z : RatComplexRect) : RatComplexRect := ⟨Z.re, Z.im.neg⟩

/-- Real-part rational interval of `Z.conj`. -/
@[simp]
lemma conj_re (Z : RatComplexRect) : Z.conj.re = Z.re := rfl

/-- Imaginary-part rational interval of `Z.conj`. -/
@[simp]
lemma conj_im (Z : RatComplexRect) : Z.conj.im = Z.im.neg := rfl

/-- Double conjugation on `RatComplexRect` is the identity. -/
@[simp]
theorem conj_conj (Z : RatComplexRect) : Z.conj.conj = Z := by
  ext <;> simp

/-- Soundness of rational complex rectangular conjugation. -/
theorem mem_conj {Z : RatComplexRect} {z : ℂ} (hz : Z.mem z) :
    Z.conj.mem (starRingEnd ℂ z) := by
  rw [mem_def, conj_re, conj_im, Complex.conj_re, Complex.conj_im]
  exact ⟨hz.1, RatInterval.mem_neg hz.2⟩

/-- Multiplication of rational complex rectangles via Cartesian components. -/
def mul (Z W : RatComplexRect) : RatComplexRect :=
  ⟨(Z.re.mul W.re).sub (Z.im.mul W.im), (Z.re.mul W.im).add (Z.im.mul W.re)⟩

/-- Real-part rational interval of `Z.mul W`. -/
@[simp]
lemma mul_re (Z W : RatComplexRect) : (Z.mul W).re = (Z.re.mul W.re).sub (Z.im.mul W.im) := rfl

/-- Imaginary-part rational interval of `Z.mul W`. -/
@[simp]
lemma mul_im (Z W : RatComplexRect) : (Z.mul W).im = (Z.re.mul W.im).add (Z.im.mul W.re) := rfl

/-- Soundness of rational complex rectangular multiplication. -/
theorem mem_mul {Z W : RatComplexRect} {z w : ℂ} (hz : Z.mem z) (hw : W.mem w) :
    (Z.mul W).mem (z * w) := by
  rw [mem_def, mul_re, mul_im, Complex.mul_re, Complex.mul_im]
  exact ⟨RatInterval.mem_sub (RatInterval.mem_mul hz.1 hw.1) (RatInterval.mem_mul hz.2 hw.2),
    RatInterval.mem_add (RatInterval.mem_mul hz.1 hw.2) (RatInterval.mem_mul hz.2 hw.1)⟩

/-- Lift a computable rational complex rectangle `Z` to `ComplexRectInterval`. -/
noncomputable def toComplexRectInterval (Z : RatComplexRect) : ComplexRectInterval :=
  ⟨RealInterval.ofRatInterval Z.re, RealInterval.ofRatInterval Z.im⟩

/-- Real-part real interval of `Z.toComplexRectInterval`. -/
@[simp]
lemma toComplexRectInterval_re (Z : RatComplexRect) :
    Z.toComplexRectInterval.re = RealInterval.ofRatInterval Z.re := rfl

/-- Imaginary-part real interval of `Z.toComplexRectInterval`. -/
@[simp]
lemma toComplexRectInterval_im (Z : RatComplexRect) :
    Z.toComplexRectInterval.im = RealInterval.ofRatInterval Z.im := rfl

/-- Real-complex membership in `Z.toComplexRectInterval` coincides with `Z.mem`. -/
theorem mem_toComplexRectInterval (Z : RatComplexRect) (z : ℂ) :
    Z.toComplexRectInterval.mem z ↔ Z.mem z := by
  rw [ComplexRectInterval.mem_def, toComplexRectInterval_re, toComplexRectInterval_im, mem_def,
    RealInterval.mem_ofRatInterval, RealInterval.mem_ofRatInterval]

end RatComplexRect

end

end NumericalAnalysis

/-! ### Kernel reduction smoke tests (`by decide`) -/

private theorem ratComplexRect_conj_decide_test :
    NumericalAnalysis.RatComplexRect.conj
      ⟨⟨1, 2, by decide⟩, ⟨3, 4, by decide⟩⟩ =
      ⟨⟨1, 2, by decide⟩, ⟨-4, -3, by decide⟩⟩ := by decide

private theorem ratComplexRect_neg_decide_test :
    NumericalAnalysis.RatComplexRect.neg
      ⟨⟨1, 2, by decide⟩, ⟨-3, 4, by decide⟩⟩ =
      ⟨⟨-2, -1, by decide⟩, ⟨-4, 3, by decide⟩⟩ := by decide

private theorem ratComplexRect_rePart_ofRatInterval_decide_test :
    (NumericalAnalysis.RatComplexRect.ofRatInterval ⟨1, 2, by decide⟩).rePart =
      ⟨1, 2, by decide⟩ := by decide
