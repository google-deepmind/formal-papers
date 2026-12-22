module

public import PaperLib.Order.Lattice.TriangularNormDuality

/-!
# Residuated Implication and Residuated Triangular Norms

This module develops the theory of residuated implication on the real unit interval $[0, 1]$
associated with a triangular norm $T$, including the residuum
$R_T(x, y) = \sup \{z \in [0, 1] \mid T(z, x) \le y\}$, the characteristic predicate
`TNorm.IsResiduated`, the bundled structure `ResiduatedTNorm`, the Galois adjunction, divisibility,
and prelinearity of continuous t-norms, residuation without divisibility for Fodor's nilpotent
minimum $T_{\mathrm{NM}}$, and non-residuation of the drastic t-norm $T_{\mathrm{D}}$.

## Main declarations

- `TNorm.residSet`, `TNorm.resid`, `TNorm.IsResiduated`, `ResiduatedTNorm`: the residuum
  $R_T(x, y) = \sup \{z \in [0, 1] \mid T(z, x) \le y\}$, the predicate of being a residuated
  (left-continuous) t-norm, and the bundled structure `ResiduatedTNorm`.
- `TNorm.isResiduated_of_continuous`, `TNorm.le_resid_iff`, `TNorm.min_eq_mul_resid`,
  `TNorm.resid_max_resid`: residuation, divisibility, and prelinearity of continuous t-norms.
- `TNorm.isResiduated_nilpotentMin`, `TNorm.resid_nilpotentMin`,
  `TNorm.not_min_eq_mul_resid_nilpotentMin`, `TNorm.not_isResiduated_drastic`: residuation without
  divisibility for the nilpotent minimum, and failure of residuation for the drastic t-norm.
- `ResiduatedTNorm.lukasiewicz`, `ResiduatedTNorm.godel`, `ResiduatedTNorm.product`,
  `ResiduatedTNorm.nilpotentMin`: the canonical residuated t-norms bundled as `ResiduatedTNorm`.
-/

@[expose] public section

section ResiduatedImplication

open unitInterval

namespace TNorm

/-- The set of real values $\{z \in [0, 1] \mid T(z, x) \le y\}$ used to define the residuum
$R_T(x, y)$ of a t-norm $T$. -/
def residSet (T : TNorm) (x y : unitInterval) : Set ℝ :=
  Subtype.val '' {z : unitInterval | T z x ≤ y}

/-- Definitional expansion of `TNorm.residSet`. -/
lemma residSet_def (T : TNorm) (x y : unitInterval) :
    T.residSet x y = Subtype.val '' {z : unitInterval | T z x ≤ y} := rfl

/-- Membership criterion for the residuum set `T.residSet x y`. -/
@[simp, grind =]
lemma mem_residSet_iff (T : TNorm) {x y : unitInterval} {r : ℝ} :
    r ∈ T.residSet x y ↔ ∃ z : unitInterval, T z x ≤ y ∧ (z : ℝ) = r := Iff.rfl

/-- Zero belongs to `T.residSet x y` for every t-norm $T$ and $x, y \in [0, 1]$. -/
lemma zero_mem_residSet (T : TNorm) (x y : unitInterval) : (0 : ℝ) ∈ T.residSet x y := by
  refine ⟨0, ?_, rfl⟩
  simp only [Set.mem_ofPred_eq, T.zero_left, nonneg']

/-- The residuum set `T.residSet x y` is nonempty for every t-norm $T$ and $x, y \in [0, 1]$. -/
lemma residSet_nonempty (T : TNorm) (x y : unitInterval) : (T.residSet x y).Nonempty :=
  ⟨0, T.zero_mem_residSet x y⟩

/-- The residuum set `T.residSet x y` is bounded above by $1$. -/
lemma residSet_bddAbove (T : TNorm) (x y : unitInterval) : BddAbove (T.residSet x y) := by
  refine ⟨1, ?_⟩
  rintro r ⟨z, -, rfl⟩; exact z.property.2

/-- The supremum of `T.residSet x y` lies in the unit interval $[0, 1]$. -/
lemma sSup_residSet_mem_Icc (T : TNorm) (x y : unitInterval) :
    sSup (T.residSet x y) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨le_csSup (T.residSet_bddAbove x y) (T.zero_mem_residSet x y),
    csSup_le (T.residSet_nonempty x y) ?_⟩
  rintro r ⟨z, -, rfl⟩; exact z.property.2

/-- The residuum $R_T(x, y) = \sup \{z \in [0, 1] \mid T(z, x) \le y\}$ of a t-norm $T$ on
$[0, 1]$. -/
noncomputable def resid (T : TNorm) (x y : unitInterval) : unitInterval :=
  ⟨sSup (T.residSet x y), T.sSup_residSet_mem_Icc x y⟩

/-- Real-valued formula for the residuum $R_T(x, y)$ as the supremum of `T.residSet x y`. -/
@[simp, grind =]
lemma coe_resid (T : TNorm) (x y : unitInterval) : (T.resid x y : ℝ) = sSup (T.residSet x y) := rfl

/-- Every $z \in [0, 1]$ satisfying $T(z, x) \le y$ is bounded above by $R_T(x, y)$. -/
lemma le_resid_of_mul_le (T : TNorm) {x y z : unitInterval} (h : T z x ≤ y) : z ≤ T.resid x y := by
  rw [← Subtype.coe_le_coe, coe_resid]; exact le_csSup (T.residSet_bddAbove x y) ⟨z, h, rfl⟩

/-- A triangular norm $T$ on $[0, 1]$ is residuated (or left-continuous) if for all
$x, y, z \in [0, 1]$, $z \le R_T(x, y) \iff T(z, x) \le y$. -/
def IsResiduated (T : TNorm) : Prop := ∀ x y z : unitInterval, z ≤ T.resid x y ↔ T z x ≤ y

/-- Definitional unfolding of `TNorm.IsResiduated`. -/
@[simp, grind =]
lemma isResiduated_iff {T : TNorm} :
    T.IsResiduated ↔ ∀ x y z : unitInterval, z ≤ T.resid x y ↔ T z x ≤ y := Iff.rfl

/-- A t-norm $T$ is residuated if and only if $T(R_T(x, y), x) \le y$ for all $x, y \in [0, 1]$. -/
lemma isResiduated_iff_resid_mul_le {T : TNorm} :
    T.IsResiduated ↔ ∀ x y : unitInterval, T (T.resid x y) x ≤ y := by
  refine ⟨fun h x y ↦ (h x y (T.resid x y)).mp le_rfl, fun h x y z ↦ ?_⟩
  exact ⟨fun hz ↦ le_trans (T.mono hz le_rfl) (h x y), fun hz ↦ T.le_resid_of_mul_le hz⟩

/-- A t-norm $T$ is residuated if and only if $R_T(x, y)$ is the greatest element of
$\{z \in [0, 1] \mid T(z, x) \le y\}$ for all $x, y \in [0, 1]$. -/
lemma isResiduated_iff_isGreatest {T : TNorm} : T.IsResiduated ↔
      ∀ x y : unitInterval, IsGreatest {z : unitInterval | T z x ≤ y} (T.resid x y) := by
  rw [isResiduated_iff_resid_mul_le]
  exact ⟨fun h x y ↦ ⟨h x y, fun _ hz ↦ T.le_resid_of_mul_le hz⟩, fun h x y ↦ (h x y).1⟩

/-- For a residuated t-norm $T$, $T(R_T(x, y), x) \le y$ for all $x, y \in [0, 1]$. -/
lemma IsResiduated.resid_mul_le {T : TNorm} (hT : T.IsResiduated) (x y : unitInterval) :
    T (T.resid x y) x ≤ y := (hT x y (T.resid x y)).mp le_rfl

/-- For a residuated t-norm $T$, $T(x, R_T(x, y)) \le y$ for all $x, y \in [0, 1]$. -/
lemma IsResiduated.mul_resid_le {T : TNorm} (hT : T.IsResiduated) (x y : unitInterval) :
    T x (T.resid x y) ≤ y := by
  rw [T.comm]; exact hT.resid_mul_le x y

/-- For a residuated t-norm $T$, $x \le y$ if and only if $R_T(x, y) = 1$. -/
lemma IsResiduated.le_iff_resid_eq_one {T : TNorm} (hT : T.IsResiduated) {x y : unitInterval} :
    x ≤ y ↔ T.resid x y = 1 := by
  refine ⟨fun hxy ↦ le_antisymm le_one' ?_, fun h1 ↦ ?_⟩
  · rw [hT x y 1, T.one_left]; exact hxy
  · have hle : (1 : unitInterval) ≤ T.resid x y := h1.symm.le
    rw [hT x y 1, T.one_left] at hle; exact hle

/-- For a residuated t-norm $T$, $R_T(x, x) = 1$ for all $x \in [0, 1]$. -/
lemma IsResiduated.resid_self {T : TNorm} (hT : T.IsResiduated) (x : unitInterval) :
    T.resid x x = 1 := hT.le_iff_resid_eq_one.mp le_rfl

/-- For a residuated t-norm $T$, $R_T(1, y) = y$ for all $y \in [0, 1]$. -/
lemma IsResiduated.one_resid {T : TNorm} (hT : T.IsResiduated) (y : unitInterval) :
    T.resid 1 y = y := by
  apply le_antisymm
  · simpa only [T.one_right] using hT.resid_mul_le 1 y
  · rw [hT 1 y y, T.one_right]

/-- Prelinearity for any residuated t-norm $T$: $\max(R_T(x, y), R_T(y, x)) = 1$ for all
$x, y \in [0, 1]$. -/
theorem IsResiduated.resid_max_resid {T : TNorm} (hT : T.IsResiduated) (x y : unitInterval) :
    max (T.resid x y) (T.resid y x) = 1 := by
  rcases le_total x y with hxy | hyx
  · rw [hT.le_iff_resid_eq_one.mp hxy, max_eq_left le_one']
  · rw [hT.le_iff_resid_eq_one.mp hyx, max_eq_right le_one']

/-- Currying law for any residuated t-norm $T$:
$R_T(x, R_T(y, z)) = R_T(T(x, y), z)$ for all $x, y, z \in [0, 1]$. -/
theorem IsResiduated.resid_resid_eq_mul_resid {T : TNorm} (hT : T.IsResiduated)
    (x y z : unitInterval) :
    T.resid x (T.resid y z) = T.resid (T x y) z := by
  apply le_antisymm
  · rw [hT (T x y) z _, ← T.assoc, ← hT y z _, ← hT x (T.resid y z) _]
  · rw [hT x (T.resid y z) _, hT y z _, T.assoc, ← hT (T x y) z _]

/-- Exchange of antecedents for any residuated t-norm $T$:
$R_T(x, R_T(y, z)) = R_T(y, R_T(x, z))$ for all $x, y, z \in [0, 1]$. -/
theorem IsResiduated.resid_comm {T : TNorm} (hT : T.IsResiduated) (x y z : unitInterval) :
    T.resid x (T.resid y z) = T.resid y (T.resid x z) := by
  rw [hT.resid_resid_eq_mul_resid, T.comm x y, ← hT.resid_resid_eq_mul_resid]

end TNorm

/-- Bundled structure of a residuated (left-continuous) triangular norm on $[0, 1]$. -/
structure ResiduatedTNorm extends TNorm where
  /-- The residuation Galois adjunction: $z \le R_T(x, y) \iff T(z, x) \le y$. -/
  le_resid_iff' : ∀ x y z : unitInterval, z ≤ toTNorm.resid x y ↔ toTNorm z x ≤ y

namespace ResiduatedTNorm

/-- Underlying curried binary function of a bundled residuated triangular norm on $[0, 1]$. -/
@[coe]
def coeFn (T : ResiduatedTNorm) : unitInterval → unitInterval → unitInterval := T.toTNorm

/-- Coercion of a bundled residuated triangular norm to a binary operation on $[0, 1]$. -/
instance instCoeFun :
    CoeFun ResiduatedTNorm (fun _ ↦ unitInterval → unitInterval → unitInterval) where
  coe := coeFn

/-- Function coercion of the underlying `TNorm` agrees with coercion of a `ResiduatedTNorm`. -/
@[simp, grind =]
lemma coe_toTNorm (T : ResiduatedTNorm) : ⇑T.toTNorm = ⇑T := (rfl)

/-- Two bundled residuated t-norms are equal iff they agree on all pairs in $[0, 1]$. -/
@[ext]
lemma ext {T₁ T₂ : ResiduatedTNorm} (h : ∀ x y, T₁ x y = T₂ x y) : T₁ = T₂ := by
  cases T₁; cases T₂; congr; exact TNorm.ext h

/-- Pointwise dominance partial order on residuated triangular norms: $T_1 \le T_2$ if and only if
$T_1(x, y) \le T_2(x, y)$ for all $x, y \in [0, 1]$. -/
instance instPartialOrder : PartialOrder ResiduatedTNorm where
  le T₁ T₂ := ∀ x y, T₁ x y ≤ T₂ x y
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ x y := le_trans (h₁₂ x y) (h₂₃ x y)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun x y ↦ le_antisymm (h₁₂ x y) (h₂₁ x y)

/-- A residuated t-norm $T_1$ is weaker than $T_2$ ($T_1 \le T_2$) iff $T_1(x, y) \le T_2(x, y)$
for all $x, y \in [0, 1]$. -/
lemma le_def {T₁ T₂ : ResiduatedTNorm} : T₁ ≤ T₂ ↔ ∀ x y, T₁ x y ≤ T₂ x y := Iff.rfl

/-- The forgetful projection `ResiduatedTNorm.toTNorm` reflects and preserves pointwise order. -/
@[simp, grind =]
lemma toTNorm_le_toTNorm_iff {T₁ T₂ : ResiduatedTNorm} :
    T₁.toTNorm ≤ T₂.toTNorm ↔ T₁ ≤ T₂ := Iff.rfl

/-- The underlying `TNorm` of every bundled `ResiduatedTNorm` satisfies `TNorm.IsResiduated`. -/
lemma isResiduated (T : ResiduatedTNorm) : T.toTNorm.IsResiduated := T.le_resid_iff'

/-- Construct a bundled `ResiduatedTNorm` from a `TNorm` satisfying `TNorm.IsResiduated`. -/
def ofIsResiduated (T : TNorm) (hT : T.IsResiduated) : ResiduatedTNorm where
  toTNorm := T
  le_resid_iff' := hT

/-- Underlying `TNorm` of `ResiduatedTNorm.ofIsResiduated`. -/
@[simp, grind =]
lemma ofIsResiduated_toTNorm (T : TNorm) (hT : T.IsResiduated) :
    (ofIsResiduated T hT).toTNorm = T := rfl

/-- Pointwise evaluation of `ResiduatedTNorm.ofIsResiduated`. -/
@[simp, grind =]
lemma ofIsResiduated_apply (T : TNorm) (hT : T.IsResiduated) (x y : unitInterval) :
    ofIsResiduated T hT x y = T x y := rfl

/-- The residuated implication operation $R_T : [0, 1] \to [0, 1] \to [0, 1]$ of a
`ResiduatedTNorm`. -/
noncomputable def resid (T : ResiduatedTNorm) (x y : unitInterval) : unitInterval :=
  T.toTNorm.resid x y

/-- Pointwise formula for `ResiduatedTNorm.resid` in terms of `TNorm.resid`. -/
@[simp, grind =]
lemma resid_apply (T : ResiduatedTNorm) (x y : unitInterval) :
    T.resid x y = T.toTNorm.resid x y := rfl

/-- Galois adjunction for a bundled `ResiduatedTNorm`:
$z \le R_T(x, y) \iff T(z, x) \le y$ for all $x, y, z \in [0, 1]$. -/
lemma le_resid_iff (T : ResiduatedTNorm) (x y z : unitInterval) :
    z ≤ T.resid x y ↔ T z x ≤ y := T.le_resid_iff' x y z

end ResiduatedTNorm

namespace TNorm

/-- For a continuous t-norm $T$, the residuum set `T.residSet x y` is closed in $\mathbb{R}$. -/
lemma isClosed_residSet (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (x y : unitInterval) : IsClosed (T.residSet x y) := by
  have hsub : IsClosed {z : unitInterval | T z x ≤ y} :=
    isClosed_Iic.preimage (hT.comp (continuous_id.prodMk continuous_const))
  exact (hsub.isCompact.image continuous_subtypeVal).isClosed

/-- For a continuous t-norm $T$, the residuum $R_T(x, y)$ satisfies $T(R_T(x, y), x) \le y$. -/
lemma resid_mul_le (T : TNorm) (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (x y : unitInterval) : T (T.resid x y) x ≤ y := by
  rcases (T.isClosed_residSet hT x y).csSup_mem (T.residSet_nonempty x y)
    (T.residSet_bddAbove x y) with ⟨z, hz, hzeq⟩
  have hzr : z = T.resid x y := Subtype.ext hzeq
  exact hzr ▸ hz

/-- For a continuous t-norm $T$, $T(x, R_T(x, y)) \le y$. -/
lemma mul_resid_le (T : TNorm) (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (x y : unitInterval) : T x (T.resid x y) ≤ y := by
  rw [T.comm]; exact T.resid_mul_le hT x y

/-- For a continuous t-norm $T$, $R_T(x, y)$ is the greatest element of
$\{z \in [0, 1] \mid T(z, x) \le y\}$. -/
lemma isGreatest_resid (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2)) (x y : unitInterval) :
    IsGreatest {z : unitInterval | T z x ≤ y} (T.resid x y) :=
  ⟨T.resid_mul_le hT x y, fun _ hz ↦ T.le_resid_of_mul_le hz⟩

/-- Every continuous t-norm $T$ on $[0, 1]$ is residuated. -/
theorem isResiduated_of_continuous (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2)) :
    T.IsResiduated := isResiduated_iff_resid_mul_le.mpr (T.resid_mul_le hT)

/-- Adjointness property of the residuum $R_T$ of a continuous t-norm $T$:
$z \le R_T(x, y) \iff T(z, x) \le y$ for all $x, y, z \in [0, 1]$. -/
theorem le_resid_iff (T : TNorm) (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2))
    (x y z : unitInterval) : z ≤ T.resid x y ↔ T z x ≤ y := T.isResiduated_of_continuous hT x y z

/-- Divisibility for a continuous t-norm $T$: $\min(x, y) = T(x, R_T(x, y))$ for all
$x, y \in [0, 1]$. -/
theorem min_eq_mul_resid (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2)) (x y : unitInterval) :
    min x y = T x (T.resid x y) := by
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy, (T.isResiduated_of_continuous hT).le_iff_resid_eq_one.mp hxy, T.one_right]
  · rw [min_eq_right hyx]
    refine le_antisymm ?_ (T.mul_resid_le hT x y)
    have hcont : Continuous (fun z : unitInterval ↦ T z x) :=
      hT.comp (continuous_id.prodMk continuous_const)
    have hmem : y ∈ Set.Icc (T 0 x) (T 1 x) := by
      rw [T.zero_left, T.one_left]; exact ⟨nonneg', hyx⟩
    rcases intermediate_value_Icc nonneg' hcont.continuousOn hmem with ⟨z₀, -, hTz₀⟩
    have hz₀ : z₀ ≤ T.resid x y := (T.le_resid_iff hT x y z₀).mpr hTz₀.le
    calc
      y = T z₀ x := hTz₀.symm
      _ ≤ T (T.resid x y) x := T.mono hz₀ le_rfl
      _ = T x (T.resid x y) := T.comm _ _

/-- Prelinearity for a continuous t-norm $T$: $\max(R_T(x, y), R_T(y, x)) = 1$ for all
$x, y \in [0, 1]$. -/
theorem resid_max_resid (T : TNorm)
    (hT : Continuous (fun p : unitInterval × unitInterval ↦ T p.1 p.2)) (x y : unitInterval) :
    max (T.resid x y) (T.resid y x) = 1 := (T.isResiduated_of_continuous hT).resid_max_resid x y

/-- The Łukasiewicz t-norm $T_{\mathrm{L}}$ is residuated. -/
theorem isResiduated_lukasiewicz : lukasiewicz.IsResiduated :=
  lukasiewicz.isResiduated_of_continuous continuous_lukasiewicz

/-- The Gödel t-norm $T_{\mathrm{G}}$ is residuated. -/
theorem isResiduated_godel : godel.IsResiduated := godel.isResiduated_of_continuous continuous_godel

/-- The product t-norm $T_{\mathrm{P}}$ is residuated. -/
theorem isResiduated_product : product.IsResiduated :=
  product.isResiduated_of_continuous continuous_product

/-- Explicit closed-form formula for the residuum of the nilpotent minimum t-norm:
$1$ if $x \le y$, and $\max(1 - x, y)$ if $x > y$. -/
noncomputable def nilpotentMinResidFun (x y : unitInterval) : unitInterval := by
  classical exact if x ≤ y then 1 else max (σ x) y

/-- Real-valued formula for `TNorm.nilpotentMinResidFun`. -/
lemma coe_nilpotentMinResidFun (x y : unitInterval) : (nilpotentMinResidFun x y : ℝ) =
      if (x : ℝ) ≤ (y : ℝ) then 1 else max (1 - (x : ℝ)) (y : ℝ) := by
  classical
  dsimp [nilpotentMinResidFun]; by_cases h : x ≤ y
  · have h' : (x : ℝ) ≤ (y : ℝ) := h; simp only [h, h', ↓reduceIte]; rfl
  · have h' : ¬ (x : ℝ) ≤ (y : ℝ) := h; simp only [h, h', ↓reduceIte]; rfl

/-- Residuation equivalence between `TNorm.nilpotentMin` and `TNorm.nilpotentMinResidFun`. -/
lemma nilpotentMin_le_iff_le_nilpotentMinResidFun (x y z : unitInterval) :
    nilpotentMin z x ≤ y ↔ z ≤ nilpotentMinResidFun x y := by
  classical
  rw [← Subtype.coe_le_coe, ← Subtype.coe_le_coe, coe_nilpotentMin, coe_nilpotentMinResidFun,
    min_def, max_def]
  split_ifs <;> (constructor <;> intro h <;> linarith [x.property.1, x.property.2, y.property.1,
      y.property.2, z.property.1, z.property.2])

/-- The residuum of `TNorm.nilpotentMin` agrees pointwise with `TNorm.nilpotentMinResidFun`. -/
lemma resid_nilpotentMin_eq_nilpotentMinResidFun (x y : unitInterval) :
    nilpotentMin.resid x y = nilpotentMinResidFun x y := by
  refine le_antisymm ?_ (nilpotentMin.le_resid_of_mul_le
    ((nilpotentMin_le_iff_le_nilpotentMinResidFun x y _).mpr le_rfl))
  rw [← Subtype.coe_le_coe, coe_resid]
  refine csSup_le (nilpotentMin.residSet_nonempty x y) ?_
  rintro r ⟨z, hz, rfl⟩; exact (nilpotentMin_le_iff_le_nilpotentMinResidFun x y z).mp hz

/-- The residuum of the nilpotent minimum t-norm $T_{\mathrm{NM}}$ equals $1$ when $x \le y$ and
$\max(1 - x, y)$ when $x > y$. -/
theorem resid_nilpotentMin (x y : unitInterval) [Decidable (x ≤ y)] :
    nilpotentMin.resid x y = if x ≤ y then 1 else max (σ x) y := by
  rw [resid_nilpotentMin_eq_nilpotentMinResidFun]; dsimp [nilpotentMinResidFun]; split_ifs <;> rfl

/-- The nilpotent minimum t-norm $T_{\mathrm{NM}}$ is residuated. -/
theorem isResiduated_nilpotentMin : nilpotentMin.IsResiduated := fun x y z ↦ by
  rw [resid_nilpotentMin_eq_nilpotentMinResidFun]
  exact (nilpotentMin_le_iff_le_nilpotentMinResidFun x y z).symm

/-- The nilpotent minimum t-norm $T_{\mathrm{NM}}$ does not satisfy the divisibility law
$\min(x, y) = T_{\mathrm{NM}}(x, R_{T_{\mathrm{NM}}}(x, y))$. -/
theorem not_min_eq_mul_resid_nilpotentMin : ¬ ∀ x y : unitInterval,
      min x y = nilpotentMin x (nilpotentMin.resid x y) := by
  intro h; have hval := h threeQuartersUnitInterval quarterUnitInterval
  have hmin : min threeQuartersUnitInterval quarterUnitInterval = quarterUnitInterval := by
    apply min_eq_right
    rw [← Subtype.coe_le_coe, coe_quarterUnitInterval, coe_threeQuartersUnitInterval]; norm_num
  rw [hmin, nilpotentMin.comm] at hval; exact nilpotentMin_threeQuarters_ne_quarter _ hval.symm

/-- The drastic t-norm $T_{\mathrm{D}}$ is not residuated. -/
theorem not_isResiduated_drastic : ¬ drastic.IsResiduated := by
  intro hres; set r := drastic.resid halfUnitInterval 0
  have hr0 : drastic r halfUnitInterval ≤ 0 := hres.resid_mul_le halfUnitInterval 0
  have hr_ne_one : r ≠ 1 := fun hr1 ↦ by
    rw [hr1, drastic.one_left] at hr0
    exact halfUnitInterval_ne_zero (le_antisymm hr0 nonneg')
  have hr_lt_one : (r : ℝ) < 1 := lt_of_le_of_ne r.property.2 fun h ↦ hr_ne_one (Subtype.ext h)
  let m : unitInterval := ⟨((r : ℝ) + 1) / 2, by linarith [r.property.1], by linarith⟩
  have hm_ne_one : m ≠ 1 := fun hm1 ↦ by
    have hval : ((r : ℝ) + 1) / 2 = 1 := congrArg Subtype.val hm1; linarith
  have hmax : max m halfUnitInterval ≠ 1 :=
    mt max_eq_one_iff.mp (not_or.mpr ⟨hm_ne_one, halfUnitInterval_ne_one⟩)
  have hm_drastic : drastic m halfUnitInterval ≤ 0 := by rw [drastic_eq_zero_of_max_ne_one hmax]
  have hm_le_r : ((r : ℝ) + 1) / 2 ≤ (r : ℝ) := drastic.le_resid_of_mul_le hm_drastic
  linarith

/-- There exists a residuated triangular norm on $[0, 1]$. -/
lemma exists_isResiduated : ∃ T : TNorm, T.IsResiduated := ⟨godel, isResiduated_godel⟩

/-- Not every triangular norm on $[0, 1]$ is residuated. -/
lemma exists_not_isResiduated : ∃ T : TNorm, ¬ T.IsResiduated := ⟨drastic, not_isResiduated_drastic⟩

end TNorm

namespace ResiduatedTNorm

/-- The Łukasiewicz t-norm bundled as a `ResiduatedTNorm`. -/
def lukasiewicz : ResiduatedTNorm := ofIsResiduated TNorm.lukasiewicz TNorm.isResiduated_lukasiewicz

/-- Underlying `TNorm` of `ResiduatedTNorm.lukasiewicz`. -/
@[simp, grind =]
lemma lukasiewicz_toTNorm : lukasiewicz.toTNorm = TNorm.lukasiewicz := rfl

/-- Real-valued formula for `ResiduatedTNorm.lukasiewicz`:
$T_{\mathrm{L}}(x, y) = \max(0, x + y - 1)$. -/
@[simp, grind =]
lemma coe_lukasiewicz (x y : unitInterval) :
    (lukasiewicz x y : ℝ) = max 0 (x.val + y.val - 1) := rfl

/-- The Gödel t-norm bundled as a `ResiduatedTNorm`. -/
def godel : ResiduatedTNorm := ofIsResiduated TNorm.godel TNorm.isResiduated_godel

/-- Underlying `TNorm` of `ResiduatedTNorm.godel`. -/
@[simp, grind =]
lemma godel_toTNorm : godel.toTNorm = TNorm.godel := rfl

/-- Pointwise formula for `ResiduatedTNorm.godel`: $T_{\mathrm{G}}(x, y) = \min(x, y)$. -/
@[simp, grind =]
lemma godel_apply (x y : unitInterval) : godel x y = min x y := rfl

/-- Real-valued formula for `ResiduatedTNorm.godel`: $T_{\mathrm{G}}(x, y) = \min(x, y)$. -/
@[simp, grind =]
lemma coe_godel (x y : unitInterval) : (godel x y : ℝ) = min x.val y.val := rfl

/-- The product t-norm bundled as a `ResiduatedTNorm`. -/
def product : ResiduatedTNorm := ofIsResiduated TNorm.product TNorm.isResiduated_product

/-- Underlying `TNorm` of `ResiduatedTNorm.product`. -/
@[simp, grind =]
lemma product_toTNorm : product.toTNorm = TNorm.product := rfl

/-- Pointwise formula for `ResiduatedTNorm.product`: $T_{\mathrm{P}}(x, y) = x \cdot y$. -/
@[simp, grind =]
lemma product_apply (x y : unitInterval) : ResiduatedTNorm.product x y = x * y := rfl

/-- Real-valued formula for `ResiduatedTNorm.product`: $T_{\mathrm{P}}(x, y) = x \cdot y$. -/
@[simp, grind =]
lemma coe_product (x y : unitInterval) : (product x y : ℝ) = x.val * y.val := rfl

/-- Fodor's nilpotent minimum t-norm bundled as a `ResiduatedTNorm`. -/
noncomputable def nilpotentMin : ResiduatedTNorm :=
  ofIsResiduated TNorm.nilpotentMin TNorm.isResiduated_nilpotentMin

/-- Underlying `TNorm` of `ResiduatedTNorm.nilpotentMin`. -/
@[simp, grind =]
lemma nilpotentMin_toTNorm : nilpotentMin.toTNorm = TNorm.nilpotentMin := rfl

/-- Pointwise formula for `ResiduatedTNorm.nilpotentMin`. -/
@[simp, grind =]
lemma nilpotentMin_apply (x y : unitInterval) [Decidable ((x : ℝ) + (y : ℝ) ≤ 1)] :
    ResiduatedTNorm.nilpotentMin x y = if (x : ℝ) + (y : ℝ) ≤ 1 then 0 else min x y :=
  TNorm.nilpotentMin_apply x y

/-- Real-valued formula for `ResiduatedTNorm.nilpotentMin`. -/
lemma coe_nilpotentMin (x y : unitInterval) [Decidable ((x : ℝ) + (y : ℝ) ≤ 1)] :
    (ResiduatedTNorm.nilpotentMin x y : ℝ) =
      if (x : ℝ) + (y : ℝ) ≤ 1 then 0 else min (x : ℝ) (y : ℝ) :=
  TNorm.coe_nilpotentMin x y

/-- `ResiduatedTNorm` is nontrivial, witnessed by `godel` and `product`. -/
instance instNontrivial : Nontrivial ResiduatedTNorm := by
  refine ⟨godel, product, fun h ↦ ?_⟩
  have hu : (godel halfUnitInterval halfUnitInterval : ℝ) =
      (product halfUnitInterval halfUnitInterval : ℝ) :=
    congrArg Subtype.val (congrFun₂ (congrArg coeFn h) halfUnitInterval halfUnitInterval)
  rw [coe_godel, coe_product, coe_halfUnitInterval] at hu
  norm_num at hu

end ResiduatedTNorm

end ResiduatedImplication
