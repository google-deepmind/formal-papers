module

public import PaperLib.Analysis.Normed.PadicHilbertDirectSum

/-!
# Adjointable Operators, Unitaries, and Projections on Non-Archimedean Inner Product Spaces

This module develops the theory of adjointable continuous linear operators between non-Archimedean
inner product spaces over an ultrametric normed field `K`. Because a non-Archimedean inner product
`padicInner K` is symmetric and `K`-bilinear (without field conjugation), adjoints are unique when
they exist, the adjoint operation is `K`-linear and anti-multiplicative, and canonical coordinate
inclusions and projections on `X × Y`, `ι → X`, and `C₀(I, X)` form adjoint pairs whose composites
are self-adjoint idempotent projections.

## Main declarations

* `ContinuousLinearMap.IsPadicAdjointPair`, `ContinuousLinearMap.isPadicAdjointPair_def`,
  `ContinuousLinearMap.isPadicAdjointPair_iff`, `ContinuousLinearMap.IsPadicAdjointPair.unique`,
  `ContinuousLinearMap.IsPadicAdjointPair.symm`: adjoint-pair relation, uniqueness, symmetry,
  algebraic closure (`id`, `zero`, `add`, `neg`, `sub`, `smul`, `comp`, `one`, `mul`, `pow`), and
  canonical coordinate pairs (`isPadicAdjointPair_inl_fst`, `isPadicAdjointPair_inr_snd`,
  `isPadicAdjointPair_single_proj`, `isPadicAdjointPair_singleCLM_evalCLM`).
* `ContinuousLinearMap.IsPadicAdjointable`, `ContinuousLinearMap.isPadicAdjointable_def`,
  `ContinuousLinearMap.isPadicAdjointable_iff`, `ContinuousLinearMap.IsPadicAdjointable.adjoint`:
  existence and canonical choice of the unique p-adic adjoint `T*`, involution
  (`adjoint_adjoint`), and full algebraic rules (`adjoint_id`, `adjoint_zero`, `adjoint_add`,
  `adjoint_neg`, `adjoint_sub`, `adjoint_smul`, `adjoint_comp`, `adjoint_one`, `adjoint_mul`,
  `adjoint_pow`).
* `ContinuousLinearMap.IsPadicIsometry`, `ContinuousLinearMap.IsPadicUnitary`,
  `ContinuousLinearMap.IsPadicSelfAdjoint`, `ContinuousLinearMap.IsPadicProjection`: operator
  classes on `X →L[K] X` with unfolding equivalences, algebraic closure, and canonical coordinate
  projections (`isPadicProjection_inl_comp_fst`, `isPadicProjection_inr_comp_snd`,
  `isPadicProjection_single_comp_proj`, `isPadicProjection_singleCLM_comp_evalCLM`).

## References

* K. Mahesh Krishna, *p-adic Magic Contractions, p-adic von Neumann Inequality and p-adic
  Sz.-Nagy Dilation*, arXiv:2209.12012 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace ContinuousLinearMap

open NormedSpace ZeroAtInfty

/-! ### Adjoint pairs and adjointability between non-Archimedean inner product spaces -/

section AdjointBetweenSpaces

variable {K X Y Z : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X] [PadicInnerProductSpace K X]
  [NormedAddCommGroup Y] [IsUltrametricDist Y] [NormedSpace K Y] [PadicInnerProductSpace K Y]

/-- Two bounded linear operators `T : X →L[K] Y` and `S : Y →L[K] X` form a *p-adic adjoint pair*
if `padicInner K (T x) y = padicInner K x (S y)` for all `x : X` and `y : Y`. -/
def IsPadicAdjointPair (T : X →L[K] Y) (S : Y →L[K] X) : Prop :=
  ∀ (x : X) (y : Y), padicInner K (T x) y = padicInner K x (S y)

/-- Definitional unfolding equality for `ContinuousLinearMap.IsPadicAdjointPair`. -/
theorem isPadicAdjointPair_def (T : X →L[K] Y) (S : Y →L[K] X) :
    IsPadicAdjointPair T S = ∀ (x : X) (y : Y), padicInner K (T x) y = padicInner K x (S y) := by
  unfold IsPadicAdjointPair
  rfl

@[simp, grind =]
theorem isPadicAdjointPair_iff {T : X →L[K] Y} {S : Y →L[K] X} :
    IsPadicAdjointPair T S ↔ ∀ (x : X) (y : Y), padicInner K (T x) y = padicInner K x (S y) :=
  Iff.rfl

/-- By nondegeneracy of `padicInner`, the adjoint of a bounded linear operator is unique whenever
it exists. -/
theorem IsPadicAdjointPair.unique {T : X →L[K] Y} {S₁ S₂ : Y →L[K] X}
    (h₁ : IsPadicAdjointPair T S₁) (h₂ : IsPadicAdjointPair T S₂) : S₁ = S₂ := by
  ext y
  exact PadicInnerProductSpace.eq_of_forall_padicInner_eq_right (K := K) fun x ↦
    (h₁ x y).symm.trans (h₂ x y)

/-- By symmetry of `padicInner`, the adjoint-pair relation is symmetric. -/
theorem IsPadicAdjointPair.symm {T : X →L[K] Y} {S : Y →L[K] X}
    (h : IsPadicAdjointPair T S) : IsPadicAdjointPair S T :=
  fun y x ↦ (PadicInnerProductSpace.padicInner_symm (K := K) (S y) x).trans <|
    (h x y).symm.trans (PadicInnerProductSpace.padicInner_symm (K := K) (T x) y)

/-- The identity operator is its own p-adic adjoint. -/
theorem isPadicAdjointPair_id :
    IsPadicAdjointPair (ContinuousLinearMap.id K X) (ContinuousLinearMap.id K X) :=
  fun _ _ ↦ rfl

/-- The zero operator between two non-Archimedean inner product spaces is adjoint to the reverse
zero operator. -/
theorem isPadicAdjointPair_zero :
    IsPadicAdjointPair (0 : X →L[K] Y) (0 : Y →L[K] X) :=
  fun x y ↦ by simp

/-- Sum of p-adic adjoint pairs. -/
theorem IsPadicAdjointPair.add {T₁ T₂ : X →L[K] Y} {S₁ S₂ : Y →L[K] X}
    (h₁ : IsPadicAdjointPair T₁ S₁) (h₂ : IsPadicAdjointPair T₂ S₂) :
    IsPadicAdjointPair (T₁ + T₂) (S₁ + S₂) :=
  fun x y ↦ by simp [h₁ x y, h₂ x y]

/-- Negation of a p-adic adjoint pair. -/
theorem IsPadicAdjointPair.neg {T : X →L[K] Y} {S : Y →L[K] X}
    (h : IsPadicAdjointPair T S) : IsPadicAdjointPair (-T) (-S) :=
  fun x y ↦ by simp [h x y]

/-- Difference of p-adic adjoint pairs. -/
theorem IsPadicAdjointPair.sub {T₁ T₂ : X →L[K] Y} {S₁ S₂ : Y →L[K] X}
    (h₁ : IsPadicAdjointPair T₁ S₁) (h₂ : IsPadicAdjointPair T₂ S₂) :
    IsPadicAdjointPair (T₁ - T₂) (S₁ - S₂) :=
  fun x y ↦ by simp [h₁ x y, h₂ x y]

/-- Scalar multiplication of a p-adic adjoint pair (bilinear, with no conjugation). -/
theorem IsPadicAdjointPair.smul (c : K) {T : X →L[K] Y} {S : Y →L[K] X}
    (h : IsPadicAdjointPair T S) : IsPadicAdjointPair (c • T) (c • S) :=
  fun x y ↦ by simp [h x y]

/-- Composition reverses the order in a p-adic adjoint pair: `(T ∘ T')* = T'* ∘ T*`. -/
theorem IsPadicAdjointPair.comp
    [NormedAddCommGroup Z] [IsUltrametricDist Z] [NormedSpace K Z] [PadicInnerProductSpace K Z]
    {T : Y →L[K] Z} {S : Z →L[K] Y} {T' : X →L[K] Y} {S' : Y →L[K] X}
    (h : IsPadicAdjointPair T S) (h' : IsPadicAdjointPair T' S') :
    IsPadicAdjointPair (T.comp T') (S'.comp S) :=
  fun x z ↦ (h (T' x) z).trans (h' x (S z))

/-- Left summand inclusion `inl K X Y` and first projection `fst K X Y` form a p-adic adjoint
pair. -/
theorem isPadicAdjointPair_inl_fst :
    IsPadicAdjointPair (ContinuousLinearMap.inl K X Y) (ContinuousLinearMap.fst K X Y) :=
  fun x q ↦ by simp [inl_apply]

/-- Right summand inclusion `inr K X Y` and second projection `snd K X Y` form a p-adic adjoint
pair. -/
theorem isPadicAdjointPair_inr_snd :
    IsPadicAdjointPair (ContinuousLinearMap.inr K X Y) (ContinuousLinearMap.snd K X Y) :=
  fun y q ↦ by simp [inr_apply]

/-- Coordinate inclusion `single i` and coordinate projection `proj i` on a finite direct sum
`ι → X` form a p-adic adjoint pair. -/
theorem isPadicAdjointPair_single_proj {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    IsPadicAdjointPair
      (ContinuousLinearMap.single (R := K) (φ := fun _ : ι ↦ X) i)
      (ContinuousLinearMap.proj (R := K) (φ := fun _ : ι ↦ X) i) :=
  fun x f ↦ padicInner_pi_single_left i x f

/-- Coordinate inclusion `singleCLM K i` and point evaluation `evalCLM K i` on a discrete
`c₀`-direct sum `C₀(I, X)` form a p-adic adjoint pair. -/
theorem isPadicAdjointPair_singleCLM_evalCLM [CompleteSpace K] {I : Type*}
    [TopologicalSpace I] [DiscreteTopology I] [DecidableEq I] (i : I) :
    IsPadicAdjointPair
      (ZeroAtInftyContinuousMap.singleCLM K (β := X) i)
      (ZeroAtInftyContinuousMap.evalCLM K (β := X) i) :=
  fun x f ↦ by simp

/-- A bounded linear operator `T : X →L[K] Y` between non-Archimedean inner product spaces is
*p-adic adjointable* if there exists `S : Y →L[K] X` forming a p-adic adjoint pair with `T`. -/
def IsPadicAdjointable (T : X →L[K] Y) : Prop :=
  ∃ S : Y →L[K] X, IsPadicAdjointPair T S

/-- Definitional unfolding equality for `ContinuousLinearMap.IsPadicAdjointable`. -/
theorem isPadicAdjointable_def (T : X →L[K] Y) :
    IsPadicAdjointable T = ∃ S : Y →L[K] X, IsPadicAdjointPair T S := by
  unfold IsPadicAdjointable
  rfl

/-- Unfolding equivalence for `ContinuousLinearMap.IsPadicAdjointable`. -/
theorem isPadicAdjointable_iff {T : X →L[K] Y} :
    IsPadicAdjointable T ↔ ∃ S : Y →L[K] X, IsPadicAdjointPair T S :=
  Iff.rfl

/-- The unique p-adic adjoint `T* : Y →L[K] X` of an adjointable operator `T : X →L[K] Y`. -/
noncomputable def IsPadicAdjointable.adjoint {T : X →L[K] Y} (hT : IsPadicAdjointable T) :
    Y →L[K] X :=
  (isPadicAdjointable_iff.mp hT).choose

/-- `T` and `hT.adjoint` form a p-adic adjoint pair. -/
theorem IsPadicAdjointable.isPadicAdjointPair {T : X →L[K] Y} (hT : IsPadicAdjointable T) :
    IsPadicAdjointPair T hT.adjoint :=
  (isPadicAdjointable_iff.mp hT).choose_spec

/-- Defining inner-product identity `padicInner K (T x) y = padicInner K x (hT.adjoint y)`. -/
theorem IsPadicAdjointable.padicInner_map_left {T : X →L[K] Y} (hT : IsPadicAdjointable T)
    (x : X) (y : Y) :
    padicInner K (T x) y = padicInner K x (hT.adjoint y) :=
  hT.isPadicAdjointPair x y

/-- Symmetric inner-product identity `padicInner K (hT.adjoint y) x = padicInner K y (T x)`. -/
theorem IsPadicAdjointable.padicInner_adjoint_left {T : X →L[K] Y} (hT : IsPadicAdjointable T)
    (y : Y) (x : X) :
    padicInner K (hT.adjoint y) x = padicInner K y (T x) :=
  hT.isPadicAdjointPair.symm y x

/-- Characterization of the p-adic adjoint by the adjoint-pair relation. -/
theorem IsPadicAdjointable.adjoint_eq_iff {T : X →L[K] Y} (hT : IsPadicAdjointable T)
    {S : Y →L[K] X} :
    hT.adjoint = S ↔ IsPadicAdjointPair T S :=
  ⟨fun h ↦ h ▸ hT.isPadicAdjointPair, fun h ↦ hT.isPadicAdjointPair.unique h⟩

/-- Any operator `S` forming a p-adic adjoint pair with `T` equals `hT.adjoint`. -/
theorem IsPadicAdjointPair.adjoint_eq {T : X →L[K] Y} {S : Y →L[K] X}
    (hTS : IsPadicAdjointPair T S)
    (hT : IsPadicAdjointable T := isPadicAdjointable_iff.mpr ⟨S, hTS⟩) :
    hT.adjoint = S :=
  hT.adjoint_eq_iff.mpr hTS

/-- The p-adic adjoint of an adjointable operator is itself adjointable, with adjoint `T`. -/
theorem IsPadicAdjointable.adjoint_isPadicAdjointable {T : X →L[K] Y}
    (hT : IsPadicAdjointable T) :
    IsPadicAdjointable hT.adjoint :=
  isPadicAdjointable_iff.mpr ⟨T, hT.isPadicAdjointPair.symm⟩

@[simp, grind =]
theorem IsPadicAdjointable.adjoint_adjoint {T : X →L[K] Y} (hT : IsPadicAdjointable T) :
    hT.adjoint_isPadicAdjointable.adjoint = T :=
  hT.isPadicAdjointPair.symm.adjoint_eq hT.adjoint_isPadicAdjointable

/-- The identity operator on `X` is p-adic adjointable. -/
theorem isPadicAdjointable_id : IsPadicAdjointable (ContinuousLinearMap.id K X) :=
  isPadicAdjointable_iff.mpr ⟨ContinuousLinearMap.id K X, isPadicAdjointPair_id⟩

/-- The zero operator is p-adic adjointable. -/
theorem isPadicAdjointable_zero : IsPadicAdjointable (0 : X →L[K] Y) :=
  isPadicAdjointable_iff.mpr ⟨0, isPadicAdjointPair_zero⟩

/-- Sum of p-adic adjointable operators. -/
theorem IsPadicAdjointable.add {T₁ T₂ : X →L[K] Y}
    (h₁ : IsPadicAdjointable T₁) (h₂ : IsPadicAdjointable T₂) :
    IsPadicAdjointable (T₁ + T₂) :=
  isPadicAdjointable_iff.mpr
    ⟨h₁.adjoint + h₂.adjoint, h₁.isPadicAdjointPair.add h₂.isPadicAdjointPair⟩

/-- Negation of a p-adic adjointable operator. -/
theorem IsPadicAdjointable.neg {T : X →L[K] Y} (h : IsPadicAdjointable T) :
    IsPadicAdjointable (-T) :=
  isPadicAdjointable_iff.mpr ⟨-h.adjoint, h.isPadicAdjointPair.neg⟩

/-- Difference of p-adic adjointable operators. -/
theorem IsPadicAdjointable.sub {T₁ T₂ : X →L[K] Y}
    (h₁ : IsPadicAdjointable T₁) (h₂ : IsPadicAdjointable T₂) :
    IsPadicAdjointable (T₁ - T₂) :=
  isPadicAdjointable_iff.mpr
    ⟨h₁.adjoint - h₂.adjoint, h₁.isPadicAdjointPair.sub h₂.isPadicAdjointPair⟩

/-- Scalar multiple of a p-adic adjointable operator. -/
theorem IsPadicAdjointable.smul (c : K) {T : X →L[K] Y} (h : IsPadicAdjointable T) :
    IsPadicAdjointable (c • T) :=
  isPadicAdjointable_iff.mpr ⟨c • h.adjoint, h.isPadicAdjointPair.smul c⟩

/-- Composition of p-adic adjointable operators. -/
theorem IsPadicAdjointable.comp
    [NormedAddCommGroup Z] [IsUltrametricDist Z] [NormedSpace K Z] [PadicInnerProductSpace K Z]
    {T : Y →L[K] Z} {T' : X →L[K] Y}
    (h : IsPadicAdjointable T) (h' : IsPadicAdjointable T') :
    IsPadicAdjointable (T.comp T') :=
  isPadicAdjointable_iff.mpr
    ⟨h'.adjoint.comp h.adjoint, h.isPadicAdjointPair.comp h'.isPadicAdjointPair⟩

@[simp, grind =]
theorem IsPadicAdjointable.adjoint_id
    (h : IsPadicAdjointable (ContinuousLinearMap.id K X) := isPadicAdjointable_id) :
    h.adjoint = ContinuousLinearMap.id K X :=
  isPadicAdjointPair_id.adjoint_eq h

@[simp, grind =]
theorem IsPadicAdjointable.adjoint_zero
    (h : IsPadicAdjointable (0 : X →L[K] Y) := isPadicAdjointable_zero) :
    h.adjoint = 0 :=
  isPadicAdjointPair_zero.adjoint_eq h

/-- Adjoint of a sum of adjointable operators. -/
theorem IsPadicAdjointable.adjoint_add {T₁ T₂ : X →L[K] Y}
    (h₁ : IsPadicAdjointable T₁) (h₂ : IsPadicAdjointable T₂)
    (h : IsPadicAdjointable (T₁ + T₂) := h₁.add h₂) :
    h.adjoint = h₁.adjoint + h₂.adjoint :=
  (h₁.isPadicAdjointPair.add h₂.isPadicAdjointPair).adjoint_eq h

/-- Adjoint of a negated adjointable operator. -/
theorem IsPadicAdjointable.adjoint_neg {T : X →L[K] Y}
    (hT : IsPadicAdjointable T) (h : IsPadicAdjointable (-T) := hT.neg) :
    h.adjoint = -hT.adjoint :=
  hT.isPadicAdjointPair.neg.adjoint_eq h

/-- Adjoint of a difference of adjointable operators. -/
theorem IsPadicAdjointable.adjoint_sub {T₁ T₂ : X →L[K] Y}
    (h₁ : IsPadicAdjointable T₁) (h₂ : IsPadicAdjointable T₂)
    (h : IsPadicAdjointable (T₁ - T₂) := h₁.sub h₂) :
    h.adjoint = h₁.adjoint - h₂.adjoint :=
  (h₁.isPadicAdjointPair.sub h₂.isPadicAdjointPair).adjoint_eq h

/-- Adjoint of a scalar multiple of an adjointable operator. -/
theorem IsPadicAdjointable.adjoint_smul (c : K) {T : X →L[K] Y}
    (hT : IsPadicAdjointable T) (h : IsPadicAdjointable (c • T) := hT.smul c) :
    h.adjoint = c • hT.adjoint :=
  (hT.isPadicAdjointPair.smul c).adjoint_eq h

/-- Adjoint of a composite of adjointable operators: `(T ∘ T')* = T'* ∘ T*`. -/
theorem IsPadicAdjointable.adjoint_comp
    [NormedAddCommGroup Z] [IsUltrametricDist Z] [NormedSpace K Z] [PadicInnerProductSpace K Z]
    {T : Y →L[K] Z} {T' : X →L[K] Y}
    (hT : IsPadicAdjointable T) (hT' : IsPadicAdjointable T')
    (h : IsPadicAdjointable (T.comp T') := hT.comp hT') :
    h.adjoint = hT'.adjoint.comp hT.adjoint :=
  (hT.isPadicAdjointPair.comp hT'.isPadicAdjointPair).adjoint_eq h

end AdjointBetweenSpaces

/-! ### Endomorphism algebra and operator classes on `X →L[K] X` -/

section Endomorphisms

variable {K X : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X] [PadicInnerProductSpace K X]

/-- `1 : X →L[K] X` is self-adjoint as a p-adic adjoint pair. -/
theorem isPadicAdjointPair_one : IsPadicAdjointPair (1 : X →L[K] X) (1 : X →L[K] X) :=
  isPadicAdjointPair_id

/-- Product of p-adic adjoint pairs on `X →L[K] X`: `(T₁ * T₂)* = S₂ * S₁`. -/
theorem IsPadicAdjointPair.mul {T₁ T₂ S₁ S₂ : X →L[K] X}
    (h₁ : IsPadicAdjointPair T₁ S₁) (h₂ : IsPadicAdjointPair T₂ S₂) :
    IsPadicAdjointPair (T₁ * T₂) (S₂ * S₁) :=
  h₁.comp h₂

/-- Powers of a p-adic adjoint pair: `(T ^ n)* = S ^ n`. -/
theorem IsPadicAdjointPair.pow {T S : X →L[K] X} (h : IsPadicAdjointPair T S) (n : ℕ) :
    IsPadicAdjointPair (T ^ n) (S ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using isPadicAdjointPair_one
  | succ n ih => rw [pow_succ, pow_succ']; exact ih.mul h

/-- `1 : X →L[K] X` is p-adic adjointable. -/
theorem isPadicAdjointable_one : IsPadicAdjointable (1 : X →L[K] X) :=
  isPadicAdjointable_id

/-- Product of p-adic adjointable endomorphisms. -/
theorem IsPadicAdjointable.mul {T₁ T₂ : X →L[K] X}
    (h₁ : IsPadicAdjointable T₁) (h₂ : IsPadicAdjointable T₂) :
    IsPadicAdjointable (T₁ * T₂) :=
  h₁.comp h₂

/-- Natural-number power of a p-adic adjointable endomorphism. -/
theorem IsPadicAdjointable.pow {T : X →L[K] X} (hT : IsPadicAdjointable T) (n : ℕ) :
    IsPadicAdjointable (T ^ n) :=
  isPadicAdjointable_iff.mpr ⟨hT.adjoint ^ n, hT.isPadicAdjointPair.pow n⟩

/-- The p-adic adjoint of `1 : X →L[K] X` is `1`. -/
@[grind =]
theorem IsPadicAdjointable.adjoint_one
    (h : IsPadicAdjointable (1 : X →L[K] X) := isPadicAdjointable_one) :
    h.adjoint = 1 :=
  isPadicAdjointPair_one.adjoint_eq h

/-- Adjoint of a product of adjointable endomorphisms: `(T₁ * T₂)* = T₂* * T₁*`. -/
theorem IsPadicAdjointable.adjoint_mul {T₁ T₂ : X →L[K] X}
    (h₁ : IsPadicAdjointable T₁) (h₂ : IsPadicAdjointable T₂)
    (h : IsPadicAdjointable (T₁ * T₂) := h₁.mul h₂) :
    h.adjoint = h₂.adjoint * h₁.adjoint :=
  (h₁.isPadicAdjointPair.mul h₂.isPadicAdjointPair).adjoint_eq h

/-- Adjoint of a power of an adjointable endomorphism: `(T ^ n)* = (T*) ^ n`. -/
theorem IsPadicAdjointable.adjoint_pow {T : X →L[K] X}
    (hT : IsPadicAdjointable T) (n : ℕ)
    (h : IsPadicAdjointable (T ^ n) := hT.pow n) :
    h.adjoint = hT.adjoint ^ n :=
  (hT.isPadicAdjointPair.pow n).adjoint_eq h

/-! #### Isometries, unitaries, self-adjoint operators, and projections -/

/-- A bounded linear operator `T : X →L[K] X` on a non-Archimedean inner product space is a
*p-adic isometry* if it is adjointable and `T* * T = 1`. -/
def IsPadicIsometry (T : X →L[K] X) : Prop :=
  ∃ hT : IsPadicAdjointable T, hT.adjoint * T = 1

/-- Definitional unfolding equality for `ContinuousLinearMap.IsPadicIsometry`. -/
theorem isPadicIsometry_def (T : X →L[K] X) :
    IsPadicIsometry T = ∃ hT : IsPadicAdjointable T, hT.adjoint * T = 1 := by
  unfold IsPadicIsometry
  rfl

@[simp, grind =]
theorem isPadicIsometry_iff {T : X →L[K] X} :
    IsPadicIsometry T ↔ ∃ S : X →L[K] X, IsPadicAdjointPair T S ∧ S * T = 1 := by
  constructor
  · rintro ⟨hT, hmul⟩
    exact ⟨hT.adjoint, hT.isPadicAdjointPair, hmul⟩
  · rintro ⟨S, hTS, hmul⟩
    have hT : IsPadicAdjointable T := isPadicAdjointable_iff.mpr ⟨S, hTS⟩
    refine ⟨hT, ?_⟩
    rwa [hTS.adjoint_eq hT]

/-- Every p-adic isometry is p-adic adjointable. -/
theorem IsPadicIsometry.isPadicAdjointable {T : X →L[K] X} (hT : IsPadicIsometry T) :
    IsPadicAdjointable T :=
  hT.choose

/-- Left-inverse identity `T* * T = 1` for a p-adic isometry. -/
theorem IsPadicIsometry.adjoint_mul {T : X →L[K] X} (hT : IsPadicIsometry T) :
    hT.isPadicAdjointable.adjoint * T = 1 :=
  hT.choose_spec

/-- The identity operator `1 : X →L[K] X` is a p-adic isometry. -/
theorem isPadicIsometry_one : IsPadicIsometry (1 : X →L[K] X) :=
  ⟨isPadicAdjointable_one, by rw [IsPadicAdjointable.adjoint_one, mul_one]⟩

/-- Product of two p-adic isometries. -/
theorem IsPadicIsometry.mul {T₁ T₂ : X →L[K] X}
    (h₁ : IsPadicIsometry T₁) (h₂ : IsPadicIsometry T₂) :
    IsPadicIsometry (T₁ * T₂) := by
  refine isPadicIsometry_iff.mpr
    ⟨h₂.isPadicAdjointable.adjoint * h₁.isPadicAdjointable.adjoint,
      h₁.isPadicAdjointable.isPadicAdjointPair.mul h₂.isPadicAdjointable.isPadicAdjointPair, ?_⟩
  calc
    (h₂.isPadicAdjointable.adjoint * h₁.isPadicAdjointable.adjoint) * (T₁ * T₂)
      = h₂.isPadicAdjointable.adjoint * (h₁.isPadicAdjointable.adjoint * T₁) * T₂ := by
          simp only [mul_assoc]
    _ = 1 := by rw [h₁.adjoint_mul, mul_one, h₂.adjoint_mul]

/-- Any natural-number power of a p-adic isometry is a p-adic isometry. -/
theorem IsPadicIsometry.pow {T : X →L[K] X} (hT : IsPadicIsometry T) (n : ℕ) :
    IsPadicIsometry (T ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using isPadicIsometry_one
  | succ n ih => rw [pow_succ]; exact ih.mul hT

/-- A bounded linear operator `U : X →L[K] X` on a non-Archimedean inner product space is
*p-adic unitary* if it is adjointable and satisfies `U * U* = 1` and `U* * U = 1`. -/
def IsPadicUnitary (U : X →L[K] X) : Prop :=
  ∃ hU : IsPadicAdjointable U, U * hU.adjoint = 1 ∧ hU.adjoint * U = 1

/-- Definitional unfolding equality for `ContinuousLinearMap.IsPadicUnitary`. -/
theorem isPadicUnitary_def (U : X →L[K] X) :
    IsPadicUnitary U = ∃ hU : IsPadicAdjointable U, U * hU.adjoint = 1 ∧ hU.adjoint * U = 1 := by
  unfold IsPadicUnitary
  rfl

@[simp, grind =]
theorem isPadicUnitary_iff {U : X →L[K] X} :
    IsPadicUnitary U ↔
      ∃ V : X →L[K] X, IsPadicAdjointPair U V ∧ U * V = 1 ∧ V * U = 1 := by
  constructor
  · rintro ⟨hU, hUV, hVU⟩
    exact ⟨hU.adjoint, hU.isPadicAdjointPair, hUV, hVU⟩
  · rintro ⟨V, hpair, hUV, hVU⟩
    have hU : IsPadicAdjointable U := isPadicAdjointable_iff.mpr ⟨V, hpair⟩
    refine ⟨hU, ?_, ?_⟩
    · rwa [hpair.adjoint_eq hU]
    · rwa [hpair.adjoint_eq hU]

/-- Construct `IsPadicUnitary U` from an explicit operator `V` satisfying `IsPadicAdjointPair U V`,
`U * V = 1`, and `V * U = 1`. -/
theorem IsPadicUnitary.of_isPadicAdjointPair {U V : X →L[K] X}
    (hpair : IsPadicAdjointPair U V) (hUV : U * V = 1) (hVU : V * U = 1) :
    IsPadicUnitary U :=
  isPadicUnitary_iff.mpr ⟨V, hpair, hUV, hVU⟩

/-- Every p-adic unitary operator is p-adic adjointable. -/
theorem IsPadicUnitary.isPadicAdjointable {U : X →L[K] X} (hU : IsPadicUnitary U) :
    IsPadicAdjointable U :=
  hU.choose

/-- Right-inverse identity `U * U* = 1` for a p-adic unitary operator. -/
theorem IsPadicUnitary.mul_adjoint {U : X →L[K] X} (hU : IsPadicUnitary U) :
    U * hU.isPadicAdjointable.adjoint = 1 :=
  hU.choose_spec.1

/-- Left-inverse identity `U* * U = 1` for a p-adic unitary operator. -/
theorem IsPadicUnitary.adjoint_mul {U : X →L[K] X} (hU : IsPadicUnitary U) :
    hU.isPadicAdjointable.adjoint * U = 1 :=
  hU.choose_spec.2

/-- Every p-adic unitary operator is a p-adic isometry. -/
theorem IsPadicUnitary.isPadicIsometry {U : X →L[K] X} (hU : IsPadicUnitary U) :
    IsPadicIsometry U :=
  ⟨hU.isPadicAdjointable, hU.adjoint_mul⟩

/-- The p-adic adjoint of a p-adic unitary operator is again p-adic unitary. -/
theorem IsPadicUnitary.adjoint {U : X →L[K] X} (hU : IsPadicUnitary U) :
    IsPadicUnitary hU.isPadicAdjointable.adjoint :=
  ⟨hU.isPadicAdjointable.adjoint_isPadicAdjointable,
    by simp [hU.adjoint_mul], by simp [hU.mul_adjoint]⟩

/-- The identity operator `1 : X →L[K] X` is p-adic unitary. -/
theorem isPadicUnitary_one : IsPadicUnitary (1 : X →L[K] X) :=
  ⟨isPadicAdjointable_one,
    by rw [IsPadicAdjointable.adjoint_one, mul_one],
    by rw [IsPadicAdjointable.adjoint_one, mul_one]⟩

/-- Product of two p-adic unitary operators. -/
theorem IsPadicUnitary.mul {U₁ U₂ : X →L[K] X}
    (h₁ : IsPadicUnitary U₁) (h₂ : IsPadicUnitary U₂) :
    IsPadicUnitary (U₁ * U₂) := by
  refine IsPadicUnitary.of_isPadicAdjointPair
    (h₁.isPadicAdjointable.isPadicAdjointPair.mul h₂.isPadicAdjointable.isPadicAdjointPair) ?_ ?_
  · calc
      (U₁ * U₂) * (h₂.isPadicAdjointable.adjoint * h₁.isPadicAdjointable.adjoint)
        = U₁ * (U₂ * h₂.isPadicAdjointable.adjoint) * h₁.isPadicAdjointable.adjoint := by
            simp only [mul_assoc]
      _ = 1 := by rw [h₂.mul_adjoint, mul_one, h₁.mul_adjoint]
  · calc
      (h₂.isPadicAdjointable.adjoint * h₁.isPadicAdjointable.adjoint) * (U₁ * U₂)
        = h₂.isPadicAdjointable.adjoint * (h₁.isPadicAdjointable.adjoint * U₁) * U₂ := by
            simp only [mul_assoc]
      _ = 1 := by rw [h₁.adjoint_mul, mul_one, h₂.adjoint_mul]

/-- Any natural-number power of a p-adic unitary operator is p-adic unitary. -/
theorem IsPadicUnitary.pow {U : X →L[K] X} (hU : IsPadicUnitary U) (n : ℕ) :
    IsPadicUnitary (U ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using isPadicUnitary_one
  | succ n ih => rw [pow_succ]; exact ih.mul hU

/-- A bounded linear operator `T : X →L[K] X` on a non-Archimedean inner product space is
*p-adic self-adjoint* if it is adjointable and `T* = T`. -/
def IsPadicSelfAdjoint (T : X →L[K] X) : Prop :=
  ∃ hT : IsPadicAdjointable T, hT.adjoint = T

/-- Definitional unfolding equality for `ContinuousLinearMap.IsPadicSelfAdjoint`. -/
theorem isPadicSelfAdjoint_def (T : X →L[K] X) :
    IsPadicSelfAdjoint T = ∃ hT : IsPadicAdjointable T, hT.adjoint = T := by
  unfold IsPadicSelfAdjoint
  rfl

@[simp, grind =]
theorem isPadicSelfAdjoint_iff {T : X →L[K] X} :
    IsPadicSelfAdjoint T ↔ IsPadicAdjointPair T T := by
  constructor
  · rintro ⟨hT, hadj⟩
    have h := hT.isPadicAdjointPair
    rwa [hadj] at h
  · intro hTT
    have hT : IsPadicAdjointable T := isPadicAdjointable_iff.mpr ⟨T, hTT⟩
    exact ⟨hT, hTT.adjoint_eq hT⟩

/-- Every p-adic self-adjoint operator is p-adic adjointable. -/
theorem IsPadicSelfAdjoint.isPadicAdjointable {T : X →L[K] X} (hT : IsPadicSelfAdjoint T) :
    IsPadicAdjointable T :=
  hT.choose

/-- Self-adjointness equation `hT.isPadicAdjointable.adjoint = T`. -/
@[grind =]
theorem IsPadicSelfAdjoint.adjoint_eq {T : X →L[K] X} (hT : IsPadicSelfAdjoint T) :
    hT.isPadicAdjointable.adjoint = T :=
  hT.choose_spec

/-- The zero operator `0 : X →L[K] X` is p-adic self-adjoint. -/
theorem isPadicSelfAdjoint_zero : IsPadicSelfAdjoint (0 : X →L[K] X) :=
  isPadicSelfAdjoint_iff.mpr isPadicAdjointPair_zero

/-- The identity operator `1 : X →L[K] X` is p-adic self-adjoint. -/
theorem isPadicSelfAdjoint_one : IsPadicSelfAdjoint (1 : X →L[K] X) :=
  isPadicSelfAdjoint_iff.mpr isPadicAdjointPair_one

/-- Sum of two p-adic self-adjoint operators. -/
theorem IsPadicSelfAdjoint.add {T₁ T₂ : X →L[K] X}
    (h₁ : IsPadicSelfAdjoint T₁) (h₂ : IsPadicSelfAdjoint T₂) :
    IsPadicSelfAdjoint (T₁ + T₂) :=
  isPadicSelfAdjoint_iff.mpr ((isPadicSelfAdjoint_iff.mp h₁).add (isPadicSelfAdjoint_iff.mp h₂))

/-- Negation of a p-adic self-adjoint operator. -/
theorem IsPadicSelfAdjoint.neg {T : X →L[K] X} (hT : IsPadicSelfAdjoint T) :
    IsPadicSelfAdjoint (-T) :=
  isPadicSelfAdjoint_iff.mpr (isPadicSelfAdjoint_iff.mp hT).neg

/-- Difference of two p-adic self-adjoint operators. -/
theorem IsPadicSelfAdjoint.sub {T₁ T₂ : X →L[K] X}
    (h₁ : IsPadicSelfAdjoint T₁) (h₂ : IsPadicSelfAdjoint T₂) :
    IsPadicSelfAdjoint (T₁ - T₂) :=
  isPadicSelfAdjoint_iff.mpr ((isPadicSelfAdjoint_iff.mp h₁).sub (isPadicSelfAdjoint_iff.mp h₂))

/-- Scalar multiple of a p-adic self-adjoint operator. -/
theorem IsPadicSelfAdjoint.smul (c : K) {T : X →L[K] X} (hT : IsPadicSelfAdjoint T) :
    IsPadicSelfAdjoint (c • T) :=
  isPadicSelfAdjoint_iff.mpr ((isPadicSelfAdjoint_iff.mp hT).smul c)

/-- Any natural-number power of a p-adic self-adjoint operator is p-adic self-adjoint. -/
theorem IsPadicSelfAdjoint.pow {T : X →L[K] X} (hT : IsPadicSelfAdjoint T) (n : ℕ) :
    IsPadicSelfAdjoint (T ^ n) :=
  isPadicSelfAdjoint_iff.mpr ((isPadicSelfAdjoint_iff.mp hT).pow n)

/-- A bounded linear operator `P : X →L[K] X` on a non-Archimedean inner product space is a
*p-adic projection* if it is adjointable and satisfies `P ^ 2 = P` and `P* = P`. -/
def IsPadicProjection (P : X →L[K] X) : Prop :=
  ∃ hP : IsPadicAdjointable P, P ^ 2 = P ∧ hP.adjoint = P

/-- Definitional unfolding equality for `ContinuousLinearMap.IsPadicProjection`. -/
theorem isPadicProjection_def (P : X →L[K] X) :
    IsPadicProjection P = ∃ hP : IsPadicAdjointable P, P ^ 2 = P ∧ hP.adjoint = P := by
  unfold IsPadicProjection
  rfl

@[simp, grind =]
theorem isPadicProjection_iff {P : X →L[K] X} :
    IsPadicProjection P ↔ IsPadicAdjointPair P P ∧ P ^ 2 = P := by
  constructor
  · rintro ⟨hP, hsq, hadj⟩
    have h := hP.isPadicAdjointPair
    rw [hadj] at h
    exact ⟨h, hsq⟩
  · rintro ⟨hPP, hsq⟩
    have hP : IsPadicAdjointable P := isPadicAdjointable_iff.mpr ⟨P, hPP⟩
    exact ⟨hP, hsq, hPP.adjoint_eq hP⟩

/-- Every p-adic projection is p-adic adjointable. -/
theorem IsPadicProjection.isPadicAdjointable {P : X →L[K] X} (hP : IsPadicProjection P) :
    IsPadicAdjointable P :=
  hP.choose

/-- Every p-adic projection is p-adic self-adjoint. -/
theorem IsPadicProjection.isPadicSelfAdjoint {P : X →L[K] X} (hP : IsPadicProjection P) :
    IsPadicSelfAdjoint P :=
  ⟨hP.isPadicAdjointable, hP.choose_spec.2⟩

/-- Idempotence `P ^ 2 = P` of a p-adic projection. -/
theorem IsPadicProjection.sq_eq {P : X →L[K] X} (hP : IsPadicProjection P) :
    P ^ 2 = P :=
  hP.choose_spec.1

/-- The zero operator `0 : X →L[K] X` is a p-adic projection. -/
theorem isPadicProjection_zero : IsPadicProjection (0 : X →L[K] X) :=
  isPadicProjection_iff.mpr ⟨isPadicAdjointPair_zero, by simp⟩

/-- The identity operator `1 : X →L[K] X` is a p-adic projection. -/
theorem isPadicProjection_one : IsPadicProjection (1 : X →L[K] X) :=
  isPadicProjection_iff.mpr ⟨isPadicAdjointPair_one, by simp⟩

/-- Canonical first-summand projection `inl ∘ fst` on `X × Y` is a p-adic projection. -/
theorem isPadicProjection_inl_comp_fst {Y : Type*}
    [NormedAddCommGroup Y] [IsUltrametricDist Y] [NormedSpace K Y] [PadicInnerProductSpace K Y] :
    IsPadicProjection ((ContinuousLinearMap.inl K X Y).comp (ContinuousLinearMap.fst K X Y)) := by
  refine isPadicProjection_iff.mpr
    ⟨isPadicAdjointPair_inl_fst.comp isPadicAdjointPair_inl_fst.symm, ?_⟩
  ext p <;> simp [pow_two]

/-- Canonical second-summand projection `inr ∘ snd` on `X × Y` is a p-adic projection. -/
theorem isPadicProjection_inr_comp_snd {Y : Type*}
    [NormedAddCommGroup Y] [IsUltrametricDist Y] [NormedSpace K Y] [PadicInnerProductSpace K Y] :
    IsPadicProjection ((ContinuousLinearMap.inr K X Y).comp (ContinuousLinearMap.snd K X Y)) := by
  refine isPadicProjection_iff.mpr
    ⟨isPadicAdjointPair_inr_snd.comp isPadicAdjointPair_inr_snd.symm, ?_⟩
  ext p <;> simp [pow_two]

/-- Canonical coordinate projection `(single i) ∘ (proj i)` on a finite direct sum `ι → X` is a
p-adic projection. -/
theorem isPadicProjection_single_comp_proj {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    IsPadicProjection
      ((ContinuousLinearMap.single (R := K) (φ := fun _ : ι ↦ X) i).comp
        (ContinuousLinearMap.proj (R := K) (φ := fun _ : ι ↦ X) i)) := by
  refine isPadicProjection_iff.mpr
    ⟨(isPadicAdjointPair_single_proj i).comp (isPadicAdjointPair_single_proj i).symm, ?_⟩
  ext f j
  simp [pow_two]

/-- Canonical coordinate projection `(singleCLM K i) ∘ (evalCLM K i)` on a discrete `c₀`-direct
sum `C₀(I, X)` is a p-adic projection. -/
theorem isPadicProjection_singleCLM_comp_evalCLM [CompleteSpace K] {I : Type*}
    [TopologicalSpace I] [DiscreteTopology I] [DecidableEq I] (i : I) :
    IsPadicProjection
      ((ZeroAtInftyContinuousMap.singleCLM K (β := X) i).comp
        (ZeroAtInftyContinuousMap.evalCLM K (β := X) i)) := by
  refine isPadicProjection_iff.mpr
    ⟨(isPadicAdjointPair_singleCLM_evalCLM i).comp (isPadicAdjointPair_singleCLM_evalCLM i).symm,
      ?_⟩
  ext f j
  simp [pow_two]

end Endomorphisms

end ContinuousLinearMap
