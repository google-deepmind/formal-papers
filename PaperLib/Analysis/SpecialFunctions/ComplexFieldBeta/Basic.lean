module

public import PaperLib.NumberTheory.LFunctions.ComplexGammaFactor

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Complex-Field Exponent Pairs and Gelfand–Graev–Retakh Power Functions

This module develops the foundational algebra, analysis, and scaling invariance for
Gelfand–Graev–Retakh complex-field exponent pairs and power functions on $\mathbb{C}$:

1. **Complex-field exponent pairs (`Complex.FieldExponent`)**: the lattice-fibered additive group
   $\Lambda = \{(a, a') \in \mathbb{C}^2 \mid a - a' \in \mathbb{Z}\}$, represented canonically
   without propositional fields via `fst : ℂ` and `diff : ℤ` (with `snd α := α.fst - α.diff`),
   together with its real weight `FieldExponent.floor α := (α.fst.re + α.snd.re) / 2`, the
   complex diagonal embedding `FieldExponent.ofComplex` / `FieldExponent.ofComplexHom`,
   distinguished elements `FieldExponent.unit` ($1|1$) and `FieldExponent.half` ($(1/2)|(1/2)$),
   the conjugation involution `FieldExponent.conj` swapping `(a, a')` to `(a', a)`, and the
   canonical group equivalence `FieldExponent.equivLambdaSubgroup` with
   `FieldExponent.lambdaSubgroup`.
2. **Complex-field power functions (`Complex.fieldPow`)**: the function
   $z^{\alpha} := \psi_{(a + a') / 2,\, a - a'}(z)$ built directly on `Complex.archimedeanChar`
   (normalized to `0` at `z = 0`), with complete evaluation, multiplicativity, inversion, division,
   negation, exponent-linearity, conjugation, norm, measurability, off-zero continuity, and
   holomorphicity in complex shifts.
3. **Complex multiplication scaling invariance**: Jacobian change-of-variables formulas
   `Complex.integral_comp_mul_complex` and `Complex.lintegral_comp_mul_complex` for multiplication
   by `u ≠ 0` on `ℂ`, derived from the real determinant `Complex.normSq u = ‖u‖ ^ 2`.

## Main declarations

- `Complex.FieldExponent`, `Complex.FieldExponent.snd`, `Complex.FieldExponent.floor`,
  `Complex.FieldExponent.ofComplex`, `Complex.FieldExponent.ofComplexHom`,
  `Complex.FieldExponent.unit`, `Complex.FieldExponent.half`, `Complex.FieldExponent.conj`,
  `Complex.FieldExponent.lambdaSubgroup`, `Complex.FieldExponent.equivLambdaSubgroup`:
  complex-field exponent pairs and their additive/module API.
- `Complex.fieldPow`, `Complex.fieldPow_def`, `Complex.fieldPow_eq`,
  `Complex.fieldPow_zero_left`, `Complex.fieldPow_one_left`, `Complex.fieldPow_neg_one_left`,
  `Complex.fieldPow_unit`, `Complex.fieldPow_half`, `Complex.fieldPow_ofComplex`,
  `Complex.fieldPow_zero_right`, `Complex.fieldPow_mul`, `Complex.fieldPow_inv`,
  `Complex.fieldPow_div`, `Complex.fieldPow_neg_left`, `Complex.fieldPow_add`,
  `Complex.fieldPow_sub`, `Complex.fieldPow_neg`, `Complex.fieldPow_nsmul`,
  `Complex.fieldPow_zsmul`, `Complex.fieldPow_conj`:
  complex-field power function and its algebraic identities.
- `Complex.norm_fieldPow`, `Complex.norm_fieldPow_eq_fieldPow_ofComplex`,
  `Complex.measurable_fieldPow`, `Complex.continuousOn_fieldPow`,
  `Complex.analyticAt_fieldPow_ofComplex_add`:
  norm, measurability, continuity off zero, and holomorphicity in complex shifts.
- `Complex.integral_comp_mul_complex`, `Complex.lintegral_comp_mul_complex`:
  Lebesgue and Bochner scaling invariance on `ℂ`.

## References

* Yury A. Neretin, *On the Dotsenko-Fateev complex twin of the Selberg integral and its
  extensions*, arXiv:2212.09112 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Complex

/-! ### Complex-field exponent pairs -/

/-- A Gelfand–Graev–Retakh complex-field exponent pair $(a, a') \in \mathbb{C}^2$ with
$a - a' \in \mathbb{Z}$, represented cleanly by `fst = a` and `diff = a - a'`. -/
@[ext]
structure FieldExponent where
  /-- The holomorphic exponent $a \in \mathbb{C}$. -/
  fst : ℂ
  /-- The integer difference $a - a' \in \mathbb{Z}$. -/
  diff : ℤ

namespace FieldExponent

/-- The antiholomorphic exponent $a' = a - (a - a') \in \mathbb{C}$ of a `FieldExponent`. -/
def snd (α : FieldExponent) : ℂ :=
  α.fst - α.diff

/-- Unfolding identity for `FieldExponent.snd`. -/
theorem snd_def (α : FieldExponent) : α.snd = α.fst - α.diff :=
  rfl

/-- Difference identity `α.fst - α.snd = α.diff`. -/
@[simp, grind =]
theorem fst_sub_snd (α : FieldExponent) : α.fst - α.snd = α.diff := by
  rw [snd_def]
  ring

/-- Recovery of `fst` from `snd` and `diff`. -/
theorem fst_eq_snd_add_diff (α : FieldExponent) : α.fst = α.snd + α.diff := by
  rw [snd_def]
  ring

/-- Extensionality for `FieldExponent` in terms of `fst` and `snd`. -/
theorem ext_of_fst_snd {α β : FieldExponent} (hfst : α.fst = β.fst) (hsnd : α.snd = β.snd) :
    α = β := by
  apply FieldExponent.ext hfst
  have hdiff : (α.diff : ℂ) = β.diff := by
    rw [← fst_sub_snd α, ← fst_sub_snd β, hfst, hsnd]
  exact Int.cast_injective hdiff

instance : Zero FieldExponent := ⟨⟨0, 0⟩⟩

instance : Add FieldExponent := ⟨fun α β ↦ ⟨α.fst + β.fst, α.diff + β.diff⟩⟩

instance : Neg FieldExponent := ⟨fun α ↦ ⟨-α.fst, -α.diff⟩⟩

instance : Sub FieldExponent := ⟨fun α β ↦ ⟨α.fst - β.fst, α.diff - β.diff⟩⟩

/-- The canonical additive commutative group structure on `FieldExponent`, inherited from
`ℂ × ℤ`. -/
instance instAddCommGroup : AddCommGroup FieldExponent where
  nsmul n α := ⟨(n : ℂ) * α.fst, (n : ℤ) * α.diff⟩
  zsmul k α := ⟨(k : ℂ) * α.fst, k * α.diff⟩
  zero_add α := by ext <;> exact zero_add _
  add_zero α := by ext <;> exact add_zero _
  add_assoc α β γ := by ext <;> exact add_assoc _ _ _
  add_comm α β := by ext <;> exact add_comm _ _
  neg_add_cancel α := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg α β := by ext <;> exact sub_eq_add_neg _ _
  nsmul_zero α := by
    ext
    · change ((0 : ℕ) : ℂ) * α.fst = 0
      simp
    · change ((0 : ℕ) : ℤ) * α.diff = 0
      simp
  nsmul_succ n α := by
    ext
    · change ((n + 1 : ℕ) : ℂ) * α.fst = (n : ℂ) * α.fst + α.fst
      push_cast
      ring
    · change ((n + 1 : ℕ) : ℤ) * α.diff = (n : ℤ) * α.diff + α.diff
      push_cast
      ring
  zsmul_zero' α := by
    ext
    · change ((0 : ℤ) : ℂ) * α.fst = 0
      simp
    · change (0 : ℤ) * α.diff = 0
      simp
  zsmul_succ' n α := by
    ext
    · change ((n.succ : ℤ) : ℂ) * α.fst = (n : ℂ) * α.fst + α.fst
      push_cast
      ring
    · change (n.succ : ℤ) * α.diff = (n : ℤ) * α.diff + α.diff
      push_cast
      ring
  zsmul_neg' n α := by
    ext
    · change ((Int.negSucc n : ℤ) : ℂ) * α.fst = -(((n + 1 : ℕ) : ℂ) * α.fst)
      rw [Int.negSucc_eq]
      push_cast
      ring
    · change Int.negSucc n * α.diff = -((n + 1 : ℤ) * α.diff)
      rw [Int.negSucc_eq]
      ring

-- Verify that `AddCommGroup.toIntModule` equips `FieldExponent` with a `Module ℤ` instance.
example : Module ℤ FieldExponent := inferInstance

@[simp, grind =]
theorem zero_fst : (0 : FieldExponent).fst = 0 := rfl

@[simp, grind =]
theorem zero_diff : (0 : FieldExponent).diff = 0 := rfl

@[simp, grind =]
theorem zero_snd : (0 : FieldExponent).snd = 0 := by
  simp [snd_def]

@[simp, grind =]
theorem add_fst (α β : FieldExponent) : (α + β).fst = α.fst + β.fst := rfl

@[simp, grind =]
theorem add_diff (α β : FieldExponent) : (α + β).diff = α.diff + β.diff := rfl

@[simp, grind =]
theorem add_snd (α β : FieldExponent) : (α + β).snd = α.snd + β.snd := by
  simp only [snd_def, add_fst, add_diff, Int.cast_add]
  ring

@[simp, grind =]
theorem neg_fst (α : FieldExponent) : (-α).fst = -α.fst := rfl

@[simp, grind =]
theorem neg_diff (α : FieldExponent) : (-α).diff = -α.diff := rfl

@[simp, grind =]
theorem neg_snd (α : FieldExponent) : (-α).snd = -α.snd := by
  simp only [snd_def, neg_fst, neg_diff, Int.cast_neg]
  ring

@[simp, grind =]
theorem sub_fst (α β : FieldExponent) : (α - β).fst = α.fst - β.fst := rfl

@[simp, grind =]
theorem sub_diff (α β : FieldExponent) : (α - β).diff = α.diff - β.diff := rfl

@[simp, grind =]
theorem sub_snd (α β : FieldExponent) : (α - β).snd = α.snd - β.snd := by
  simp only [snd_def, sub_fst, sub_diff, Int.cast_sub]
  ring

@[simp, grind =]
theorem nsmul_fst (n : ℕ) (α : FieldExponent) : (n • α).fst = (n : ℂ) * α.fst := rfl

@[simp, grind =]
theorem nsmul_diff (n : ℕ) (α : FieldExponent) : (n • α).diff = (n : ℤ) * α.diff := rfl

@[simp, grind =]
theorem nsmul_snd (n : ℕ) (α : FieldExponent) : (n • α).snd = (n : ℂ) * α.snd := by
  simp only [snd_def, nsmul_fst, nsmul_diff, Int.cast_mul, Int.cast_natCast]
  ring

@[simp, grind =]
theorem zsmul_fst (k : ℤ) (α : FieldExponent) : (k • α).fst = (k : ℂ) * α.fst := rfl

@[simp, grind =]
theorem zsmul_diff (k : ℤ) (α : FieldExponent) : (k • α).diff = k * α.diff := rfl

@[simp, grind =]
theorem zsmul_snd (k : ℤ) (α : FieldExponent) : (k • α).snd = (k : ℂ) * α.snd := by
  simp only [snd_def, zsmul_fst, zsmul_diff, Int.cast_mul]
  ring

/-- The real weight $\lfloor \mathbf{a} \rfloor = \frac{1}{2}\mathrm{Re}(a + a')$ controlling
integrability and homogeneity of $z^{\mathbf{a}}$. -/
noncomputable def floor (α : FieldExponent) : ℝ :=
  (α.fst.re + α.snd.re) / 2

/-- Unfolding identity for `FieldExponent.floor`. -/
theorem floor_def (α : FieldExponent) : α.floor = (α.fst.re + α.snd.re) / 2 :=
  rfl

/-- `FieldExponent.floor` equals the real part of the average `(α.fst + α.snd) / 2`. -/
theorem floor_eq (α : FieldExponent) : α.floor = ((α.fst + α.snd) / 2).re := by
  rw [floor_def]
  simp [add_re]

/-- Expressing `α.floor` in terms of `α.fst.re` and `α.diff`. -/
theorem floor_eq_fst_sub (α : FieldExponent) : α.floor = α.fst.re - (α.diff : ℝ) / 2 := by
  rw [floor_def, snd_def]
  simp only [sub_re, intCast_re]
  ring

@[simp, grind =]
theorem floor_zero : (0 : FieldExponent).floor = 0 := by
  simp [floor_def]

@[simp, grind =]
theorem floor_add (α β : FieldExponent) : (α + β).floor = α.floor + β.floor := by
  simp only [floor_def, add_fst, add_snd, add_re]
  ring

@[simp, grind =]
theorem floor_sub (α β : FieldExponent) : (α - β).floor = α.floor - β.floor := by
  simp only [floor_def, sub_fst, sub_snd, sub_re]
  ring

@[simp, grind =]
theorem floor_neg (α : FieldExponent) : (-α).floor = -α.floor := by
  simp only [floor_def, neg_fst, neg_snd, neg_re]
  ring

@[simp, grind =]
theorem floor_nsmul (n : ℕ) (α : FieldExponent) : (n • α).floor = (n : ℝ) * α.floor := by
  simp only [floor_def, nsmul_fst, nsmul_snd, mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
  ring

@[simp, grind =]
theorem floor_zsmul (k : ℤ) (α : FieldExponent) : (k • α).floor = (k : ℝ) * α.floor := by
  simp only [floor_def, zsmul_fst, zsmul_snd, mul_re, intCast_re, intCast_im, zero_mul, sub_zero]
  ring

/-- The diagonal embedding $c \mapsto (c, c) \in \Lambda$ of a complex number into
`FieldExponent`. -/
def ofComplex (c : ℂ) : FieldExponent :=
  ⟨c, 0⟩

/-- Unfolding identity for `FieldExponent.ofComplex`. -/
theorem ofComplex_def (c : ℂ) : ofComplex c = ⟨c, 0⟩ :=
  rfl

@[simp, grind =]
theorem ofComplex_fst (c : ℂ) : (ofComplex c).fst = c := rfl

@[simp, grind =]
theorem ofComplex_diff (c : ℂ) : (ofComplex c).diff = 0 := rfl

@[simp, grind =]
theorem ofComplex_snd (c : ℂ) : (ofComplex c).snd = c := by
  simp [snd_def]

@[simp, grind =]
theorem ofComplex_zero : ofComplex 0 = 0 := by
  ext <;> simp

@[simp, grind =]
theorem ofComplex_add (c d : ℂ) : ofComplex (c + d) = ofComplex c + ofComplex d := by
  ext <;> simp

@[simp, grind =]
theorem ofComplex_neg (c : ℂ) : ofComplex (-c) = -ofComplex c := by
  ext <;> simp

@[simp, grind =]
theorem ofComplex_sub (c d : ℂ) : ofComplex (c - d) = ofComplex c - ofComplex d := by
  ext <;> simp

/-- Injectivity of `FieldExponent.ofComplex`. -/
theorem ofComplex_injective : Function.Injective ofComplex := by
  intro c d h
  exact congrArg fst h

@[simp]
theorem ofComplex_inj {c d : ℂ} : ofComplex c = ofComplex d ↔ c = d :=
  ofComplex_injective.eq_iff

@[simp, grind =]
theorem floor_ofComplex (c : ℂ) : (ofComplex c).floor = c.re := by
  simp [floor_def]

/-- The diagonal embedding `FieldExponent.ofComplex` bundled as an `AddMonoidHom`. -/
def ofComplexHom : ℂ →+ FieldExponent where
  toFun := ofComplex
  map_zero' := ofComplex_zero
  map_add' := ofComplex_add

@[simp]
theorem ofComplexHom_apply (c : ℂ) : ofComplexHom c = ofComplex c := rfl

/-- The distinguished complex-field exponent $\mathbf{1} = (1, 1) \in \Lambda$. -/
def unit : FieldExponent :=
  ofComplex 1

/-- Unfolding identity for `FieldExponent.unit`. -/
theorem unit_def : unit = ofComplex 1 := rfl

@[simp, grind =]
theorem unit_fst : unit.fst = 1 := rfl

@[simp, grind =]
theorem unit_diff : unit.diff = 0 := rfl

@[simp, grind =]
theorem unit_snd : unit.snd = 1 := by
  simp [unit_def]

@[simp, grind =]
theorem floor_unit : unit.floor = 1 := by
  simp [unit_def]

/-- The distinguished half-weight exponent $\mathbf{1}/\mathbf{2} = (1/2, 1/2) \in \Lambda$. -/
noncomputable def half : FieldExponent :=
  ofComplex (1 / 2)

/-- Unfolding identity for `FieldExponent.half`. -/
theorem half_def : half = ofComplex (1 / 2) := rfl

@[simp, grind =]
theorem half_fst : half.fst = 1 / 2 := rfl

@[simp, grind =]
theorem half_diff : half.diff = 0 := rfl

@[simp, grind =]
theorem half_snd : half.snd = 1 / 2 := by
  simp [half_def]

@[simp, grind =]
theorem floor_half : half.floor = 1 / 2 := by
  simp [half_def]

@[simp, grind =]
theorem two_nsmul_half : (2 : ℕ) • half = unit := by
  ext <;> norm_num

@[simp, grind =]
theorem half_add_half : half + half = unit := by
  ext <;> norm_num

/-- Swapping the holomorphic and antiholomorphic components: $(a, a') \mapsto (a', a)$. -/
def conj (α : FieldExponent) : FieldExponent :=
  ⟨α.snd, -α.diff⟩

/-- Unfolding identity for `FieldExponent.conj`. -/
theorem conj_def (α : FieldExponent) : α.conj = ⟨α.snd, -α.diff⟩ :=
  rfl

@[simp, grind =]
theorem conj_fst (α : FieldExponent) : α.conj.fst = α.snd := rfl

@[simp, grind =]
theorem conj_diff (α : FieldExponent) : α.conj.diff = -α.diff := rfl

@[simp, grind =]
theorem conj_snd (α : FieldExponent) : α.conj.snd = α.fst := by
  rw [snd_def, conj_fst, conj_diff, snd_def]
  simp only [Int.cast_neg]
  ring

@[simp, grind =]
theorem conj_conj (α : FieldExponent) : α.conj.conj = α := by
  ext <;> simp

@[simp, grind =]
theorem conj_zero : (0 : FieldExponent).conj = 0 := by
  ext <;> simp

@[simp, grind =]
theorem conj_add (α β : FieldExponent) : (α + β).conj = α.conj + β.conj := by
  ext
  · simp
  · simp only [conj_diff, add_diff]
    ring

@[simp, grind =]
theorem conj_neg (α : FieldExponent) : (-α).conj = -α.conj := by
  ext <;> simp

@[simp, grind =]
theorem conj_sub (α β : FieldExponent) : (α - β).conj = α.conj - β.conj := by
  ext
  · simp
  · simp only [conj_diff, sub_diff]
    ring

@[simp, grind =]
theorem conj_ofComplex (c : ℂ) : (ofComplex c).conj = ofComplex c := by
  ext <;> simp

@[simp, grind =]
theorem conj_unit : unit.conj = unit := by
  simp [unit_def]

@[simp, grind =]
theorem conj_half : half.conj = half := by
  simp [half_def]

@[simp, grind =]
theorem floor_conj (α : FieldExponent) : α.conj.floor = α.floor := by
  simp only [floor_def, conj_fst, conj_snd, add_comm]

/-- The additive subgroup $\Lambda = \{(a, a') \in \mathbb{C}^2 \mid a - a' \in \mathbb{Z}\}$
inside $\mathbb{C} \times \mathbb{C}$. -/
def lambdaSubgroup : AddSubgroup (ℂ × ℂ) where
  carrier := {p : ℂ × ℂ | ∃ k : ℤ, p.1 - p.2 = k}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    refine ⟨k₁ + k₂, ?_⟩
    change (a₁ + a₂) - (b₁ + b₂) = ((k₁ + k₂ : ℤ) : ℂ)
    push_cast
    rw [← hk₁, ← hk₂]
    ring
  neg_mem' := by
    rintro ⟨a, b⟩ ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    change -a - -b = ((-k : ℤ) : ℂ)
    push_cast
    rw [← hk]
    ring

/-- Membership characterization for `FieldExponent.lambdaSubgroup`. -/
@[simp, grind =]
theorem mem_lambdaSubgroup_iff {p : ℂ × ℂ} :
    p ∈ lambdaSubgroup ↔ ∃ k : ℤ, p.1 - p.2 = k :=
  Iff.rfl

/-- Canonical additive group isomorphism between `FieldExponent` and the subgroup
`lambdaSubgroup` of `ℂ × ℂ`. -/
noncomputable def equivLambdaSubgroup : FieldExponent ≃+ lambdaSubgroup where
  toFun α := ⟨(α.fst, α.snd), ⟨α.diff, by simp⟩⟩
  invFun p := ⟨p.val.1, Int.floor (p.val.1 - p.val.2).re⟩
  left_inv α := by
    ext
    · rfl
    · simp only [fst_sub_snd, intCast_re, Int.floor_intCast]
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, ⟨k, hk⟩⟩
    have hre : (a - b).re = (k : ℝ) := by
      rw [hk, intCast_re]
    have hfl : Int.floor (a - b).re = k := by
      rw [hre, Int.floor_intCast]
    apply Subtype.ext
    ext
    · rfl
    · dsimp only
      rw [snd_def, hfl, ← hk]
      ring
  map_add' α β := by
    apply Subtype.ext
    ext <;> simp

@[simp]
theorem equivLambdaSubgroup_apply (α : FieldExponent) :
    (equivLambdaSubgroup α : ℂ × ℂ) = (α.fst, α.snd) :=
  rfl

@[simp]
theorem equivLambdaSubgroup_symm_fst (p : lambdaSubgroup) :
    (equivLambdaSubgroup.symm p).fst = p.val.1 :=
  rfl

@[simp]
theorem equivLambdaSubgroup_symm_snd (p : lambdaSubgroup) :
    (equivLambdaSubgroup.symm p).snd = p.val.2 := by
  have h := congrArg (fun q : lambdaSubgroup ↦ q.val.2) (equivLambdaSubgroup.apply_symm_apply p)
  exact h

/-- Explicit evaluation of `equivLambdaSubgroup.symm` when the integer difference `k` is given. -/
theorem equivLambdaSubgroup_symm_mk (a b : ℂ) (k : ℤ) (h : a - b = k) :
    equivLambdaSubgroup.symm ⟨(a, b), mem_lambdaSubgroup_iff.mpr ⟨k, h⟩⟩ = ⟨a, k⟩ := by
  apply equivLambdaSubgroup.injective
  simp only [AddEquiv.apply_symm_apply]
  apply Subtype.ext
  ext
  · rfl
  · simp [equivLambdaSubgroup_apply, snd_def, ← h]

end FieldExponent

/-! ### Complex-field power functions -/

/-- The Gelfand–Graev–Retakh complex-field power function
`z ^ α = |z|_ℂ^((a + a') / 2) * (z / ‖z‖)^(a - a')` (normalized to `0` at `z = 0`),
defined directly via `Complex.archimedeanChar`. -/
noncomputable def fieldPow (z : ℂ) (α : FieldExponent) : ℂ :=
  archimedeanChar ((α.fst + α.snd) / 2) α.diff z

/-- Unfolding identity for `Complex.fieldPow` in terms of `Complex.archimedeanChar`. -/
theorem fieldPow_def (z : ℂ) (α : FieldExponent) :
    fieldPow z α = archimedeanChar ((α.fst + α.snd) / 2) α.diff z :=
  rfl

/-- Explicit piecewise formula for `Complex.fieldPow`. -/
theorem fieldPow_eq (z : ℂ) (α : FieldExponent) :
    fieldPow z α =
      if z = 0 then 0 else ((‖z‖ ^ 2 : ℝ) : ℂ) ^ ((α.fst + α.snd) / 2) * (z / (‖z‖ : ℂ)) ^ α.diff :=
  by rw [fieldPow_def, archimedeanChar_def]

/-- Explicit formula for `Complex.fieldPow` away from `z = 0`. -/
theorem fieldPow_of_ne_zero {z : ℂ} (hz : z ≠ 0) (α : FieldExponent) :
    fieldPow z α =
      ((‖z‖ ^ 2 : ℝ) : ℂ) ^ ((α.fst + α.snd) / 2) * (z / (‖z‖ : ℂ)) ^ α.diff := by
  rw [fieldPow_def, archimedeanChar_of_ne_zero _ _ hz]

@[simp, grind =]
theorem fieldPow_zero_left (α : FieldExponent) : fieldPow 0 α = 0 := by
  rw [fieldPow_def, archimedeanChar_zero]

@[simp, grind =]
theorem fieldPow_one_left (α : FieldExponent) : fieldPow 1 α = 1 := by
  rw [fieldPow_def, archimedeanChar_one]

@[simp, grind =]
theorem fieldPow_neg_one_left (α : FieldExponent) : fieldPow (-1) α = (-1 : ℂ) ^ α.diff := by
  rw [fieldPow_def, archimedeanChar_of_norm_eq_one _ _ (by simp)]

/-- When `α.diff` is even, `fieldPow (-1) α = 1`. -/
theorem fieldPow_neg_one_of_even {α : FieldExponent} (h : Even α.diff) : fieldPow (-1) α = 1 := by
  rw [fieldPow_neg_one_left, h.neg_one_zpow]

/-- When `α.diff` is odd, `fieldPow (-1) α = -1`. -/
theorem fieldPow_neg_one_of_odd {α : FieldExponent} (h : Odd α.diff) : fieldPow (-1) α = -1 := by
  rw [fieldPow_neg_one_left, h.neg_one_zpow]

@[simp, grind =]
theorem fieldPow_unit (z : ℂ) : fieldPow z FieldExponent.unit = (‖z‖ : ℂ) ^ 2 := by
  by_cases hz : z = 0
  · subst hz
    simp
  · rw [fieldPow_of_ne_zero hz]
    simp

/-- `fieldPow z FieldExponent.unit` equals `z * starRingEnd ℂ z` for all `z : ℂ`. -/
theorem fieldPow_unit_eq_mul_conj (z : ℂ) :
    fieldPow z FieldExponent.unit = z * starRingEnd ℂ z := by
  rw [fieldPow_unit, mul_conj, normSq_eq_norm_sq, ofReal_pow]

@[simp, grind =]
theorem fieldPow_half (z : ℂ) : fieldPow z FieldExponent.half = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · subst hz
    simp
  · rw [fieldPow_of_ne_zero hz]
    simp only [FieldExponent.half_fst, FieldExponent.half_snd, FieldExponent.half_diff, zpow_zero,
      mul_one]
    have hhalf : ((1 / 2 : ℂ) + 1 / 2) / 2 = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hhalf, ← ofReal_cpow (sq_nonneg ‖z‖), ← Real.rpow_natCast ‖z‖ 2,
      ← Real.rpow_mul (norm_nonneg z)]
    norm_num

/-- Evaluation of `fieldPow` on diagonal complex exponents `FieldExponent.ofComplex c`. -/
theorem fieldPow_ofComplex (z c : ℂ) :
    fieldPow z (FieldExponent.ofComplex c) =
      if z = 0 then 0 else ((‖z‖ ^ 2 : ℝ) : ℂ) ^ c := by
  rw [fieldPow_eq]
  simp only [FieldExponent.ofComplex_fst, FieldExponent.ofComplex_snd, FieldExponent.ofComplex_diff,
    zpow_zero, mul_one]
  congr 2
  ring

/-- Evaluation of `fieldPow` on diagonal complex exponents away from `z = 0`. -/
theorem fieldPow_ofComplex_of_ne_zero {z : ℂ} (hz : z ≠ 0) (c : ℂ) :
    fieldPow z (FieldExponent.ofComplex c) = ((‖z‖ ^ 2 : ℝ) : ℂ) ^ c := by
  simp [fieldPow_ofComplex, hz]

@[simp, grind =]
theorem fieldPow_zero_right {z : ℂ} (hz : z ≠ 0) : fieldPow z 0 = 1 := by
  rw [fieldPow_of_ne_zero hz]
  simp

/-- Away from `z = 0`, `fieldPow z α` is nonzero. -/
theorem fieldPow_ne_zero {z : ℂ} (hz : z ≠ 0) (α : FieldExponent) : fieldPow z α ≠ 0 := by
  rw [fieldPow_of_ne_zero hz]
  have hnorm_pos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
  have hsq_ne : ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sq_pos_of_pos hnorm_pos).ne'
  have hung_ne : z / (‖z‖ : ℂ) ≠ 0 := div_ne_zero hz (ofReal_ne_zero.mpr hnorm_pos.ne')
  exact mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl hsq_ne)) (zpow_ne_zero _ hung_ne)

/-- `fieldPow z α` vanishes if and only if `z = 0`. -/
@[simp]
theorem fieldPow_eq_zero_iff {z : ℂ} {α : FieldExponent} : fieldPow z α = 0 ↔ z = 0 := by
  constructor
  · intro h
    by_contra hz
    exact fieldPow_ne_zero hz α h
  · rintro rfl
    exact fieldPow_zero_left α

/-- Multiplicativity in the base `fieldPow (z * w) α = fieldPow z α * fieldPow w α` for all
`z, w : ℂ`. -/
theorem fieldPow_mul (z w : ℂ) (α : FieldExponent) :
    fieldPow (z * w) α = fieldPow z α * fieldPow w α := by
  by_cases hz : z = 0
  · subst hz
    simp
  by_cases hw : w = 0
  · subst hw
    simp
  rw [fieldPow_def, fieldPow_def, fieldPow_def]
  exact archimedeanChar_mul _ _ hz hw

/-- Inversion in the base `fieldPow z⁻¹ α = (fieldPow z α)⁻¹` for all `z : ℂ`. -/
@[simp, grind =]
theorem fieldPow_inv (z : ℂ) (α : FieldExponent) : fieldPow z⁻¹ α = (fieldPow z α)⁻¹ := by
  by_cases hz : z = 0
  · subst hz
    simp
  have hmul : fieldPow z α * fieldPow z⁻¹ α = 1 := by
    rw [← fieldPow_mul, mul_inv_cancel₀ hz, fieldPow_one_left]
  exact eq_inv_of_mul_eq_one_right hmul

/-- Division in the base `fieldPow (z / w) α = fieldPow z α / fieldPow w α` for all `z, w : ℂ`. -/
theorem fieldPow_div (z w : ℂ) (α : FieldExponent) :
    fieldPow (z / w) α = fieldPow z α / fieldPow w α := by
  rw [div_eq_mul_inv, div_eq_mul_inv, fieldPow_mul, fieldPow_inv]

/-- Negation in the base `fieldPow (-z) α = (-1 : ℂ) ^ α.diff * fieldPow z α` for all `z : ℂ`. -/
theorem fieldPow_neg_left (z : ℂ) (α : FieldExponent) :
    fieldPow (-z) α = (-1 : ℂ) ^ α.diff * fieldPow z α := by
  rw [neg_eq_neg_one_mul, fieldPow_mul, fieldPow_neg_one_left]

/-- Additivity in the exponent: `fieldPow z (α + β) = fieldPow z α * fieldPow z β` for all
`z : ℂ`. -/
theorem fieldPow_add (z : ℂ) (α β : FieldExponent) :
    fieldPow z (α + β) = fieldPow z α * fieldPow z β := by
  by_cases hz : z = 0
  · subst hz
    simp
  have hnorm_pos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
  have hsq_ne : ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (sq_pos_of_pos hnorm_pos).ne'
  have hung_ne : z / (‖z‖ : ℂ) ≠ 0 := div_ne_zero hz (ofReal_ne_zero.mpr hnorm_pos.ne')
  have hmid : ((α + β).fst + (α + β).snd) / 2 =
      (α.fst + α.snd) / 2 + (β.fst + β.snd) / 2 := by
    simp only [FieldExponent.add_fst, FieldExponent.add_snd]
    ring
  rw [fieldPow_of_ne_zero hz, fieldPow_of_ne_zero hz, fieldPow_of_ne_zero hz, hmid,
    FieldExponent.add_diff, cpow_add _ _ hsq_ne, zpow_add₀ hung_ne]
  ring

/-- Negation in the exponent `fieldPow z (-α) = (fieldPow z α)⁻¹` for all `z : ℂ`. -/
@[simp, grind =]
theorem fieldPow_neg (z : ℂ) (α : FieldExponent) : fieldPow z (-α) = (fieldPow z α)⁻¹ := by
  by_cases hz : z = 0
  · subst hz
    simp
  have hmul : fieldPow z α * fieldPow z (-α) = 1 := by
    rw [← fieldPow_add, add_neg_cancel, fieldPow_zero_right hz]
  exact eq_inv_of_mul_eq_one_right hmul

/-- Subtraction in the exponent `fieldPow z (α - β) = fieldPow z α / fieldPow z β` for all
`z : ℂ`. -/
theorem fieldPow_sub (z : ℂ) (α β : FieldExponent) :
    fieldPow z (α - β) = fieldPow z α / fieldPow z β := by
  rw [sub_eq_add_neg, div_eq_mul_inv, fieldPow_add, fieldPow_neg]

/-- Natural-number scalar multiplication in the exponent for `z ≠ 0`. -/
theorem fieldPow_nsmul {z : ℂ} (hz : z ≠ 0) (n : ℕ) (α : FieldExponent) :
    fieldPow z (n • α) = (fieldPow z α) ^ n := by
  induction n with
  | zero => simp [hz]
  | succ n ih =>
    rw [succ_nsmul, fieldPow_add, ih, pow_succ]

/-- Integer scalar multiplication in the exponent for `z ≠ 0`. -/
theorem fieldPow_zsmul {z : ℂ} (hz : z ≠ 0) (k : ℤ) (α : FieldExponent) :
    fieldPow z (k • α) = (fieldPow z α) ^ k := by
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, natCast_zsmul, zpow_natCast]
    exact fieldPow_nsmul hz n α
  | negSucc n =>
    have hk : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
    rw [hk, neg_smul, natCast_zsmul, fieldPow_neg, fieldPow_nsmul hz (n + 1) α,
      zpow_neg, zpow_natCast]

/-- Complex conjugation of the base swaps the exponent components `α ↦ α.conj`. -/
@[simp, grind =]
theorem fieldPow_conj (z : ℂ) (α : FieldExponent) :
    fieldPow (starRingEnd ℂ z) α = fieldPow z α.conj := by
  by_cases hz : z = 0
  · subst hz
    simp
  have hconj_ne : starRingEnd ℂ z ≠ 0 := star_ne_zero.mpr hz
  have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne'
  have hang : starRingEnd ℂ z / (‖z‖ : ℂ) = (z / (‖z‖ : ℂ))⁻¹ := by
    rw [inv_div, div_eq_div_iff hnorm_ne hz, ← sq, ← ofReal_pow, ← normSq_eq_norm_sq, ← mul_conj,
      mul_comm]
  have hmid : (α.conj.fst + α.conj.snd) / 2 = (α.fst + α.snd) / 2 := by
    simp only [FieldExponent.conj_fst, FieldExponent.conj_snd]
    ring
  rw [fieldPow_of_ne_zero hconj_ne, fieldPow_of_ne_zero hz, RCLike.norm_conj, hang, inv_zpow',
    hmid, FieldExponent.conj_diff]

/-- Integer exponent identification: for `p, q : ℤ` and `z ≠ 0`,
`fieldPow z ⟨(p : ℂ), p - q⟩ = z ^ p * (starRingEnd ℂ z) ^ q`. -/
theorem fieldPow_of_int {z : ℂ} (hz : z ≠ 0) (p q : ℤ) :
    fieldPow z ⟨(p : ℂ), p - q⟩ = z ^ p * (starRingEnd ℂ z) ^ q := by
  have hmid : ((p : ℂ) + (⟨(p : ℂ), p - q⟩ : FieldExponent).snd) / 2 =
      (((p + q : ℤ) : ℂ) / 2) := by
    simp only [FieldExponent.snd_def, Int.cast_sub, Int.cast_add]
    ring
  rw [fieldPow_def, hmid]
  exact archimedeanChar_of_int_exponents p q hz

/-! ### Norm, measurability, continuity, and holomorphicity -/

/-- Modulus of `Complex.fieldPow` away from `z = 0`: `‖fieldPow z α‖ = ‖z‖ ^ (2 * α.floor)`. -/
theorem norm_fieldPow {z : ℂ} (hz : z ≠ 0) (α : FieldExponent) :
    ‖fieldPow z α‖ = ‖z‖ ^ (2 * α.floor) := by
  have hnorm_pos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
  have hsq_pos : (0 : ℝ) < ‖z‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hung_norm : ‖z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div, norm_real, Real.norm_of_nonneg hnorm_pos.le, div_self hnorm_pos.ne']
  rw [fieldPow_of_ne_zero hz, norm_mul, norm_zpow, hung_norm, one_zpow, mul_one,
    norm_cpow_eq_rpow_re_of_pos hsq_pos, ← FieldExponent.floor_eq,
    ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hnorm_pos.le, Nat.cast_ofNat]

/-- The modulus of `fieldPow z α` embeds into `ℂ` as `fieldPow z (FieldExponent.ofComplex α.floor)`
for all `z : ℂ`. -/
theorem norm_fieldPow_eq_fieldPow_ofComplex (z : ℂ) (α : FieldExponent) :
    (‖fieldPow z α‖ : ℂ) = fieldPow z (FieldExponent.ofComplex α.floor) := by
  by_cases hz : z = 0
  · subst hz
    simp
  rw [norm_fieldPow hz, fieldPow_ofComplex_of_ne_zero hz, ← ofReal_cpow (sq_nonneg ‖z‖),
    ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z), Nat.cast_ofNat]

private lemma measurable_cpow_const (c : ℂ) : Measurable (fun z : ℂ ↦ z ^ c) := by
  simp_rw [cpow_def]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (continuous_exp.measurable.comp (measurable_log.mul_const c))

private lemma measurable_zpow_complex (k : ℤ) : Measurable (fun z : ℂ ↦ z ^ k) := by
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact measurable_id.pow_const n
  | negSucc n =>
    simp only [zpow_negSucc]
    exact (measurable_id.pow_const (n + 1)).inv

/-- Measurability of `z ↦ fieldPow z α` on `ℂ`. -/
theorem measurable_fieldPow (α : FieldExponent) : Measurable (fun z : ℂ ↦ fieldPow z α) := by
  simp_rw [fieldPow_eq]
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  have h1 : Measurable (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ) ^ ((α.fst + α.snd) / 2)) :=
    (measurable_cpow_const _).comp (continuous_ofReal.comp (continuous_norm.pow 2)).measurable
  have h2 : Measurable (fun z : ℂ ↦ (z / (‖z‖ : ℂ)) ^ α.diff) :=
    (measurable_zpow_complex α.diff).comp
      (measurable_id.div (continuous_ofReal.comp continuous_norm).measurable)
  exact h1.mul h2

/-- Pointwise continuity of `z ↦ fieldPow z α` at every `z ≠ 0`. -/
theorem continuousAt_fieldPow {z : ℂ} (hz : z ≠ 0) (α : FieldExponent) :
    ContinuousAt (fun w : ℂ ↦ fieldPow w α) z := by
  have hnorm_pos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
  have hslit : ((‖z‖ ^ 2 : ℝ) : ℂ) ∈ slitPlane := by
    left
    rw [ofReal_re]
    exact sq_pos_of_pos hnorm_pos
  have hbase_cont : Continuous (fun w : ℂ ↦ ((‖w‖ ^ 2 : ℝ) : ℂ)) :=
    continuous_ofReal.comp (continuous_norm.pow 2)
  have h1 : ContinuousAt (fun w : ℂ ↦ ((‖w‖ ^ 2 : ℝ) : ℂ) ^ ((α.fst + α.snd) / 2)) z :=
    ContinuousAt.comp (g := fun w : ℂ ↦ w ^ ((α.fst + α.snd) / 2))
      (f := fun w : ℂ ↦ ((‖w‖ ^ 2 : ℝ) : ℂ))
      (continuousAt_cpow_const hslit) hbase_cont.continuousAt
  have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hnorm_pos.ne'
  have hung_cont : ContinuousAt (fun w : ℂ ↦ w / (‖w‖ : ℂ)) z :=
    continuousAt_id.div (continuous_ofReal.comp continuous_norm).continuousAt hnorm_ne
  have hung_ne : z / (‖z‖ : ℂ) ≠ 0 := div_ne_zero hz hnorm_ne
  have h2 : ContinuousAt (fun w : ℂ ↦ (w / (‖w‖ : ℂ)) ^ α.diff) z :=
    hung_cont.zpow₀ _ (Or.inl hung_ne)
  have hprod := h1.mul h2
  refine hprod.congr ?_
  filter_upwards [isOpen_ne.eventually_mem hz] with w hw
  exact (fieldPow_of_ne_zero hw α).symm

/-- Continuity of `z ↦ fieldPow z α` on the punctured plane `{(0 : ℂ)}ᶜ`. -/
theorem continuousOn_fieldPow (α : FieldExponent) :
    ContinuousOn (fun z : ℂ ↦ fieldPow z α) ({(0 : ℂ)}ᶜ) :=
  fun _ hz ↦ (continuousAt_fieldPow hz α).continuousWithinAt

/-- When `0 < α.floor`, `z ↦ fieldPow z α` extends continuously across `z = 0` (`fieldPow 0 α = 0`)
and is continuous on all of `ℂ`. -/
theorem continuous_fieldPow_of_floor_pos {α : FieldExponent} (hα : 0 < α.floor) :
    Continuous (fun z : ℂ ↦ fieldPow z α) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    rw [ContinuousAt, fieldPow_zero_left, tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_eq : (fun w : ℂ ↦ ‖fieldPow w α‖) = fun w : ℂ ↦ ‖w‖ ^ (2 * α.floor) := by
      ext w
      by_cases hw : w = 0
      · subst hw
        simp [Real.zero_rpow (by positivity : (2 : ℝ) * α.floor ≠ 0)]
      · exact norm_fieldPow hw α
    rw [hnorm_eq]
    have htend : ContinuousAt (fun w : ℂ ↦ ‖w‖ ^ (2 * α.floor)) 0 :=
      (continuous_norm.rpow_const (fun _ ↦ Or.inr (by positivity))).continuousAt
    simpa [Real.zero_rpow (by positivity : (2 : ℝ) * α.floor ≠ 0)] using htend.tendsto
  · exact continuousAt_fieldPow hz α

/-- Complex-analyticity of `s ↦ fieldPow z (FieldExponent.ofComplex s + α)` at every `s : ℂ`,
for any fixed `z : ℂ`. -/
theorem analyticAt_fieldPow_ofComplex_add (z : ℂ) (α : FieldExponent) (s : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ fieldPow z (FieldExponent.ofComplex w + α)) s := by
  by_cases hz : z = 0
  · subst hz
    simpa only [fieldPow_zero_left] using analyticAt_const
  have hnorm_pos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
  have hslit : ((‖z‖ ^ 2 : ℝ) : ℂ) ∈ slitPlane := by
    left
    rw [ofReal_re]
    exact sq_pos_of_pos hnorm_pos
  have hfun : (fun w : ℂ ↦ fieldPow z (FieldExponent.ofComplex w + α)) =
      fun w : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (w + (α.fst + α.snd) / 2) * (z / (‖z‖ : ℂ)) ^ α.diff := by
    ext w
    rw [fieldPow_of_ne_zero hz]
    have hmid : ((FieldExponent.ofComplex w + α).fst + (FieldExponent.ofComplex w + α).snd) / 2 =
        w + (α.fst + α.snd) / 2 := by
      simp only [FieldExponent.add_fst, FieldExponent.add_snd, FieldExponent.ofComplex_fst,
        FieldExponent.ofComplex_snd]
      ring
    rw [hmid, FieldExponent.add_diff, FieldExponent.ofComplex_diff, zero_add]
  rw [hfun]
  have hexp : AnalyticAt ℂ (fun w : ℂ ↦ w + (α.fst + α.snd) / 2) s :=
    analyticAt_id.add analyticAt_const
  exact ((analyticAt_const.cpow hexp hslit)).mul analyticAt_const

/-! ### Scaling invariance of Lebesgue and Bochner integrals on `ℂ` -/

private lemma map_volume_mulLeft_complex {u : ℂ} (hu : u ≠ 0) :
    Measure.map (MeasurableEquiv.mulLeft₀ u hu) (volume : Measure ℂ) =
      ENNReal.ofReal (‖u‖ ^ 2)⁻¹ • (volume : Measure ℂ) := by
  let fL : ℂ →ₗ[ℂ] ℂ := u • LinearMap.id
  let L : ℂ →ₗ[ℝ] ℂ := fL.restrictScalars ℝ
  have hL_eq : (L : ℂ → ℂ) = MeasurableEquiv.mulLeft₀ u hu := by
    ext z
    simp [L, fL]
  have hfL_det : fL.det = u := by
    simp [fL]
  have hL_det : L.det = ‖u‖ ^ 2 := by
    rw [LinearMap.det_restrictScalars_eq_normSq fL, hfL_det, normSq_eq_norm_sq]
  have hL_det_ne : L.det ≠ 0 := by
    rw [hL_det]
    exact (sq_pos_of_pos (norm_pos_iff.mpr hu)).ne'
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ) hL_det_ne
  rw [hL_eq] at hmap
  rw [hmap, hL_det, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖u‖))]

/-- Scaling invariance of the Lebesgue integral `∫⁻` on `ℂ` under multiplication by `u ≠ 0`. -/
theorem lintegral_comp_mul_complex (g : ℂ → ℝ≥0∞) {u : ℂ} (hu : u ≠ 0) :
    ∫⁻ z : ℂ, g (u * z) = (ENNReal.ofReal (‖u‖ ^ 2))⁻¹ * ∫⁻ z : ℂ, g z := by
  have hu_sq : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  calc
    ∫⁻ z : ℂ, g (u * z)
        = ∫⁻ y : ℂ, g y ∂Measure.map (MeasurableEquiv.mulLeft₀ u hu) volume :=
      (lintegral_map_equiv g (MeasurableEquiv.mulLeft₀ u hu)).symm
    _ = ∫⁻ y : ℂ, g y ∂(ENNReal.ofReal (‖u‖ ^ 2)⁻¹ • volume) := by
      rw [map_volume_mulLeft_complex hu]
    _ = ENNReal.ofReal (‖u‖ ^ 2)⁻¹ * ∫⁻ z : ℂ, g z := by
      rw [lintegral_smul_measure, smul_eq_mul]
    _ = (ENNReal.ofReal (‖u‖ ^ 2))⁻¹ * ∫⁻ z : ℂ, g z := by
      rw [ENNReal.ofReal_inv_of_pos hu_sq]

/-- Scaling invariance of the Bochner integral `∫` on `ℂ` under multiplication by `u ≠ 0`. -/
theorem integral_comp_mul_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) {u : ℂ} (hu : u ≠ 0) :
    ∫ z : ℂ, f (u * z) = (‖u‖ ^ 2)⁻¹ • ∫ z : ℂ, f z := by
  classical
  by_cases hE : CompleteSpace E
  · calc
      ∫ z : ℂ, f (u * z)
          = ∫ y : ℂ, f y ∂Measure.map (MeasurableEquiv.mulLeft₀ u hu) volume :=
        (integral_map_equiv (MeasurableEquiv.mulLeft₀ u hu) f).symm
      _ = ∫ y : ℂ, f y ∂(ENNReal.ofReal (‖u‖ ^ 2)⁻¹ • volume) := by
        rw [map_volume_mulLeft_complex hu]
      _ = (‖u‖ ^ 2)⁻¹ • ∫ z : ℂ, f z := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg ‖u‖))]
  · simp [integral_of_not_completeSpace, hE]

/-- Multiplication by `u ≠ 0` preserves Lebesgue integrability on `ℂ`. -/
theorem integrable_comp_mul_complex_iff {E : Type*} [NormedAddCommGroup E]
    (f : ℂ → E) {u : ℂ} (hu : u ≠ 0) :
    Integrable (fun z : ℂ ↦ f (u * z)) ↔ Integrable f := by
  have hu_sq : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have heq : (fun z : ℂ ↦ f (u * z)) = f ∘ (MeasurableEquiv.mulLeft₀ u hu) := rfl
  rw [heq, ← integrable_map_equiv (MeasurableEquiv.mulLeft₀ u hu) f,
    map_volume_mulLeft_complex hu, integrable_smul_measure
      ((ENNReal.ofReal_pos.mpr (inv_pos.mpr hu_sq)).ne') ENNReal.ofReal_ne_top]

/-! ### Concrete non-vacuity evaluations -/

/-- Concrete evaluation witness: `(1 + I) ^ (2 | 1) = 2 + 2 * I`. -/
theorem fieldPow_one_add_I_two_one_witness :
    fieldPow (1 + I) ⟨2, 1⟩ = 2 + 2 * I := by
  have hz : (1 + I : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
  have h := fieldPow_of_int hz 2 1
  simp only [Int.cast_ofNat, show (2 : ℤ) - 1 = 1 by rfl] at h
  rw [h, zpow_two, zpow_one]
  simp only [map_add, map_one, conj_I]
  rw [show (1 + I) * (1 + I) * (1 + -I) = 1 + I - I ^ 2 - I * I ^ 2 by ring, I_sq]
  ring

/-- Concrete evaluation witness: `(-1) ^ α = -1` on odd `diff` (`α = ⟨2, 1⟩`). -/
theorem fieldPow_neg_one_odd_witness : fieldPow (-1) ⟨2, 1⟩ = -1 :=
  fieldPow_neg_one_of_odd ⟨0, by norm_num⟩

/-- Concrete evaluation witness: `(-1) ^ α = 1` on even `diff` (`α = ⟨2, 2⟩`). -/
theorem fieldPow_neg_one_even_witness : fieldPow (-1) ⟨2, 2⟩ = 1 :=
  fieldPow_neg_one_of_even ⟨1, by norm_num⟩

end Complex
