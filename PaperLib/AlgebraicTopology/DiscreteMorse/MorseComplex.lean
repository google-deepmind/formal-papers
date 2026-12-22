module

public import PaperLib.AlgebraicTopology.DiscreteMorse.Trajectory

/-!
# The Forman Discrete Morse Complex and Homological Equivalence

Forman's discrete Morse complexes over unital rings, coboundary duality, flow stabilization,
`∂² = 0`, `δ² = 0`, and simplicial-to-Morse homology/cohomology linear isomorphisms.
 Errata: None.

## References

* Anupam Mondal, Sajal Mukherjee, Pritam Chandra Pramanik, *Cancellation of a critical pair in
  discrete Morse theory and its effect on (co)boundary operators*, arXiv:2502.06520 (2025)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open CategoryTheory
open TauCeti (OrderedSimplicialChain)
open TauCeti.SetLike (Face)
open LinearMap (comp_add add_comp comp_id id_comp comp_assoc comp_zero zero_comp coe_comp ker
  range range_le_ker_iff mem_ker mem_range congr_fun)
open Finsupp (single linearCombination linearCombination_single lsingle_apply)
open TauCeti.OrderedSimplicialChain (boundary boundary_boundary)
universe u v
namespace AbstractSimplicialComplex

private theorem lmap_ext {X Y R : Type*} [Semiring R] {f g : (X →₀ R) →ₗ[R] (Y →₀ R)}
    (h : ∀ x y, f (single x 1) y = g (single x 1) y) : f = g :=
  Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring <| Finsupp.ext (h x)

private theorem finsum_single {X R : Type*} [Semiring R] [Finite X] (f : X → R) (x : X) :
    (∑ᶠ y : X, single y (f y)) x = f x := by
  classical
  let := Fintype.ofFinite X
  rw [finsum_eq_sum_of_fintype, sum_apply, Finset.sum_eq_single x] <;> simp +contextual

private theorem lmap_apply_sum {X Y : Type u} {R : Type v} [Semiring R] [Fintype X]
    (L : (X →₀ R) →ₗ[R] (Y →₀ R)) (c : X →₀ R) (y : Y) :
    L c y = ∑ x : X, c x * L (single x 1) y := by
  classical
  conv_lhs => rw [show c = ∑ x : X, c x • single x 1 by ext x; simp, map_sum, sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_apply, smul_eq_mul]

private theorem bd_apply_sum {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (q : ℕ)
    (c : OrderedSimplicialChain K R (q + 1)) (τ : K.RealizationCell q)
    [Fintype (K.RealizationCell (q + 1))] : boundary R q c τ = ∑ σ, c σ * σ.incidence R τ :=
  (lmap_apply_sum _ c τ).trans <|
    Finset.sum_congr rfl fun σ _ ↦ congrArg (c σ * ·) (σ.boundary_single_one_apply R τ)

private def trMap (R : Type v) [Ring R] {X Y : Type u} [Finite X] :
    ((X →₀ ℤ) →ₗ[ℤ] (Y →₀ ℤ)) →+ ((Y →₀ R) →ₗ[R] (X →₀ R)) :=
  let app (f : (X →₀ ℤ) →ₗ[ℤ] (Y →₀ ℤ)) :=
    linearCombination R fun y ↦ ∑ᶠ x : X, single x (f (single x 1) y : R)
  have h0 f y r x : app f (single y r) x = r * (f (single x 1) y : R) := by
    simp [app, linearCombination_single, finsum_single]
  { toFun := app, map_zero' := lmap_ext fun _ _ ↦ by simp [h0]
    map_add' _ _ := lmap_ext fun _ _ ↦ by simp [h0, mul_add] }

private theorem trMap_single {X Y : Type u} [Finite X] (f : (X →₀ ℤ) →ₗ[ℤ] (Y →₀ ℤ))
    (R : Type v) [Ring R] (y : Y) (r : R) (x : X) : trMap R f (single y r) x =
      r * (f (single x 1) y : R) := by simp [trMap, linearCombination_single, finsum_single]

private theorem trMap_id {X : Type u} [Finite X] (R : Type v) [Ring R] :
    trMap R (LinearMap.id : (X →₀ ℤ) →ₗ[ℤ] (X →₀ ℤ)) = LinearMap.id := lmap_ext fun y x ↦ by
  rcases eq_or_ne x y with rfl | h <;> simp [trMap_single, Ne.symm, *]

private theorem trMap_comp {X Y Z : Type u} [Finite X] [Finite Y] (f : (X →₀ ℤ) →ₗ[ℤ] (Y →₀ ℤ))
    (g : (Y →₀ ℤ) →ₗ[ℤ] (Z →₀ ℤ)) (R : Type v) [Ring R] :
    trMap R (g.comp f) = (trMap R f).comp (trMap R g) := by
  classical
  let := Fintype.ofFinite Y; refine lmap_ext fun z x ↦ ?_
  simp only [coe_comp, Function.comp_apply, trMap_single, one_mul]
  rw [show f (single x 1) = ∑ y : Y, f (single x 1) y • single y 1 by ext y; simp, map_sum,
    sum_apply, Int.cast_sum, lmap_apply_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [map_smul, smul_apply, smul_eq_mul, Int.cast_mul, trMap_single, one_mul, trMap_single,
    one_mul, (Int.cast_commute (g (single y 1) z) _).eq]

/-! ### 1. Morse chain modules, trajectory coefficients, and boundary/coboundary operators -/
section MorseChains
variable {ι : Type u} (K : AbstractSimplicialComplex ι)
/-- Module `\mathrm{Crit}_q^V(K) →₀ R` of `q`-dimensional discrete Morse chains on `K`. -/
abbrev DiscreteMorseChain (V : Set K.FacePair) (R : Type v) [Semiring R] (q : ℕ) : Type (max u v) :=
  K.FieldCriticalCell V q →₀ R

/-- Target cell family for the outgoing discrete Morse boundary in degree `q`. -/
@[expose] def MorsePrevCell (V : Set K.FacePair) : ℕ → Type u
  | 0 => PEmpty.{u + 1} | m + 1 => K.FieldCriticalCell V m

/-- Target module family for the outgoing discrete Morse boundary in degree `q`. -/
abbrev MorsePrevChain (V : Set K.FacePair) (R : Type v) [Semiring R] (q : ℕ) : Type (max u v) :=
  K.MorsePrevCell V q →₀ R

/-- Naive restriction `C_q(K; R) →ₗ[R] C_q^V(K; R)` onto `V`-critical `q`-cell coordinates. -/
@[expose] def morseRestrict [Finite ι] (V : Set K.FacePair) (R : Type v) [Semiring R] (q : ℕ) :
    OrderedSimplicialChain K R q →ₗ[R] K.DiscreteMorseChain V R q where
  toFun c := ∑ᶠ σ : K.FieldCriticalCell V q, c σ.val • single σ 1
  map_add' _ _ := by
    let := Fintype.ofFinite (K.FieldCriticalCell V q)
    simp [finsum_eq_sum_of_fintype, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    let := Fintype.ofFinite (K.FieldCriticalCell V q)
    simp [finsum_eq_sum_of_fintype, Finset.smul_sum, mul_smul]

@[simp, grind =] theorem morseRestrict_apply [Finite ι] (V : Set K.FacePair) (R : Type v)
    [Semiring R] (q : ℕ) (c : OrderedSimplicialChain K R q) (σ : K.FieldCriticalCell V q) :
    K.morseRestrict V R q c σ = c σ.val := by simp [morseRestrict, finsum_single]

private theorem stepPairs_append {V : Set K.FacePair} {q : ℕ} {a b c : K.RealizationCell q}
    (P : K.Trajectory V a b) (Q : K.Trajectory V b c) :
    (P.append Q).stepPairs = P.stepPairs ++ Q.stepPairs := by
  induction P with | nil => rfl | cons α hs hc hu hp r ih => exact congrArg (_ :: ·) (ih Q)

private theorem snoc_upper_steps {V : Set K.FacePair} {m : ℕ} {σ γ β' : K.RealizationCell (m + 1)}
    {α : K.RealizationCell m} (P : K.Trajectory V σ γ) (hs : α.val.val ⊆ γ.val.val)
    (hc : γ.val.val.card =
        α.val.val.card + 1) (hu : (α.val, γ.val) ∉ V) (hp : (α.val, β'.val) ∈ V) :
    (P.snoc α.val hs hc hu hp).upperCells = P.upperCells ++ [β'] ∧
      (P.snoc α.val hs hc hu hp).stepPairs = P.stepPairs ++ [(α.val, β'.val)] :=
  ⟨P.upperCells_append _, K.stepPairs_append P _⟩

private theorem traj_snoc_of_ne {K : AbstractSimplicialComplex ι} {V : Set K.FacePair}
    (hV : K.IsGradientVectorField V) {m : ℕ} {α : K.RealizationCell m} :
    ∀ {x β' : K.RealizationCell (m + 1)} (hp : (α.val, β'.val) ∈ V), x ≠ β' →
      ∀ Q : K.Trajectory V x β', ∃ (γ : K.RealizationCell (m + 1)) (hγ : γ ≠ β')
        (hs : α.val.val ⊆ γ.val.val) (P : K.Trajectory V x γ),
        Q = P.snoc α.val hs (γ.property.trans (congrArg (· + 1) α.property.symm))
          (fun hαγ ↦ hγ (Subtype.ext (hV.1.eq_of_mem_left hαγ hp))) hp
  | _, _, _, hne, .nil => absurd rfl hne
  | x, _, hp, hne, .cons _ hs _ _ hp₀ .nil => by
    cases hV.1.eq_of_mem_right hp₀ hp; exact ⟨x, hne, hs, .nil, rfl⟩
  | _, β', hp, _, .cons (β₁ := y) δ hs hc hu hp₀ (.cons δ₂ hs₂ hc₂ hu₂ hp₂ r₂) => by
    have hy : y ≠ β' := by
      rintro rfl; exact Nat.succ_ne_zero _ (hV.2 _ (.cons δ₂ hs₂ hc₂ hu₂ hp₂ r₂))
    obtain ⟨γ, hγ, hs', P, hP⟩ := traj_snoc_of_ne hV hp hy (.cons δ₂ hs₂ hc₂ hu₂ hp₂ r₂)
    exact ⟨γ, hγ, hs', .cons δ hs hc hu hp₀ P, hP ▸ rfl⟩
end MorseChains

section MorseOperators
variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
section CoeffsAndMaps
variable (V : Set K.FacePair) (R : Type v) [Ring R]
/-- Forman's `R`-valued discrete Morse boundary coefficient from `σ` to `τ`. -/
@[expose] def discreteMorseBoundaryCoeff {m : ℕ} (σ : K.FieldCriticalCell V (m + 1))
    (τ : K.FieldCriticalCell V m) : R := ∑ᶠ P : K.StepTrajectory V σ.val τ.val, P.weight R

theorem discreteMorseBoundaryCoeff_def {m : ℕ} (σ : K.FieldCriticalCell V (m +
    1)) (τ : K.FieldCriticalCell V m) :
    K.discreteMorseBoundaryCoeff V R σ τ = ∑ᶠ P : K.StepTrajectory V σ.val τ.val, P.weight R := rfl

theorem discreteMorseBoundaryCoeff_eq_sum {m : ℕ} (σ : K.FieldCriticalCell V (m +
    1)) (τ : K.FieldCriticalCell V m)
    [Fintype (K.StepTrajectory V σ.val τ.val)] : K.discreteMorseBoundaryCoeff V R σ τ =
      ∑ P : K.StepTrajectory V σ.val τ.val, P.weight R := finsum_eq_sum_of_fintype _

/-- Forman's `R`-valued discrete Morse coboundary coefficient from `τ` to `σ`. -/
@[expose] def morseCoboundaryCoeff {m : ℕ} (τ : K.FieldCriticalCell V m)
    (σ : K.FieldCriticalCell V (m + 1)) : R := ∑ᶠ Q : K.StepCoTrajectory V τ.val σ.val, Q.weight R

theorem morseCoboundaryCoeff_def {m : ℕ} (τ : K.FieldCriticalCell V m)
    (σ : K.FieldCriticalCell V (m + 1)) :
    K.morseCoboundaryCoeff V R τ σ = ∑ᶠ Q : K.StepCoTrajectory V τ.val σ.val, Q.weight R := rfl

theorem morseCoboundaryCoeff_eq_sum {m : ℕ} (τ : K.FieldCriticalCell V m)
    (σ : K.FieldCriticalCell V (m + 1))
    [Fintype (K.StepCoTrajectory V τ.val σ.val)] : K.morseCoboundaryCoeff V R τ σ =
      ∑ Q : K.StepCoTrajectory V τ.val σ.val, Q.weight R := finsum_eq_sum_of_fintype _

@[simp, grind =] theorem morseCoboundaryCoeff_eq_morseBoundaryCoeff {m : ℕ}
    (τ : K.FieldCriticalCell V m) (σ : K.FieldCriticalCell V (m + 1)) :
    K.morseCoboundaryCoeff V R τ σ = K.discreteMorseBoundaryCoeff V R σ τ :=
  (finsum_comp_equiv (K.stepTrajectoryRevEquiv V σ.val τ.val)).symm.trans <|
    finsum_congr fun P ↦ K.weight_stepTrajectoryRevEquiv V R σ.val τ.val P

/-- Discrete Morse boundary of a single critical `(m + 1)`-cell `σ`. -/
@[expose] def morseBoundaryCell {m : ℕ} (σ : K.FieldCriticalCell V (m +
  1)) : K.DiscreteMorseChain V R m :=
  ∑ᶠ τ : K.FieldCriticalCell V m, K.discreteMorseBoundaryCoeff V R σ τ • single τ 1

/-- Forman discrete Morse boundary `∂_m^V : C_{m + 1}^V(K; R) →ₗ[R] C_m^V(K; R)`. -/
@[expose] def morseBoundary (m : ℕ) : K.DiscreteMorseChain V R (m +
  1) →ₗ[R] K.DiscreteMorseChain V R m :=
  linearCombination R (K.morseBoundaryCell V R)

theorem morseBoundary_def (m : ℕ) :
    K.morseBoundary V R m = linearCombination R (K.morseBoundaryCell V R) := rfl

@[simp] theorem morseBoundary_single_one {m : ℕ} (σ : K.FieldCriticalCell V (m + 1)) :
    K.morseBoundary V R m (single σ 1) = K.morseBoundaryCell V R σ := by simp [morseBoundary_def]

/-- Outgoing discrete Morse boundary in degree `q`: `0` at `0` and `morseBoundary` at `m + 1`. -/
@[expose] def morseOutBoundary : (q : ℕ) → K.DiscreteMorseChain V R q →ₗ[R] K.MorsePrevChain V R q
  | 0 => 0 | m + 1 => K.morseBoundary V R m

@[simp, grind =] theorem morseOutBoundary_zero : K.morseOutBoundary V R 0 = 0 := rfl

@[simp, grind =] theorem morseOutBoundary_succ (m : ℕ) :
    K.morseOutBoundary V R (m + 1) = K.morseBoundary V R m := rfl

/-- Discrete Morse coboundary of a single critical `m`-cell `τ`. -/
@[expose] def morseCoboundaryCell {m : ℕ} (τ : K.FieldCriticalCell V m)
  : K.DiscreteMorseChain V R (m + 1) :=
  ∑ᶠ σ : K.FieldCriticalCell V (m + 1), K.morseCoboundaryCoeff V R τ σ • single σ 1

/-- Forman discrete Morse coboundary `δ_m^V : C_m^V(K; R) →ₗ[R] C_{m + 1}^V(K; R)`. -/
@[expose] def morseCoboundary (m : ℕ)
  : K.DiscreteMorseChain V R m →ₗ[R] K.DiscreteMorseChain V R (m + 1) :=
  linearCombination R (K.morseCoboundaryCell V R)

theorem morseCoboundary_def (m : ℕ) :
    K.morseCoboundary V R m = linearCombination R (K.morseCoboundaryCell V R) := rfl

@[simp] theorem morseCoboundary_single_one {m : ℕ} (τ : K.FieldCriticalCell V m) :
    K.morseCoboundary V R m (single τ 1) = K.morseCoboundaryCell V R τ := by simp [morseCoboundary]

/-- Incoming discrete Morse coboundary in degree `q`. -/
@[expose] def morseInCoboundary : (q : ℕ) → K.MorsePrevChain V R q →ₗ[R] K.DiscreteMorseChain V R q
  | 0 => 0 | m + 1 => K.morseCoboundary V R m

@[simp, grind =] theorem morseInCoboundary_zero : K.morseInCoboundary V R 0 = 0 := rfl

@[simp, grind =] theorem morseInCoboundary_succ (m : ℕ) :
    K.morseInCoboundary V R (m + 1) = K.morseCoboundary V R m := rfl
variable [Finite ι]
@[simp, grind =] theorem morseBoundaryCell_apply {m : ℕ} (σ : K.FieldCriticalCell V (m + 1))
    (τ : K.FieldCriticalCell V m) : K.morseBoundaryCell V R σ τ =
      K.discreteMorseBoundaryCoeff V R σ τ := by
  simp [morseBoundaryCell, finsum_single]

@[simp, grind =] theorem morseBoundary_single_apply {m : ℕ} (σ : K.FieldCriticalCell V (m +
  1)) (r : R)
    (τ : K.FieldCriticalCell V m) : K.morseBoundary V R m (single σ r) τ =
      r * K.discreteMorseBoundaryCoeff V R σ τ := by simp [morseBoundary_def]

theorem morseBoundary_apply (m : ℕ) (c : K.DiscreteMorseChain V R (m +
    1)) (τ : K.FieldCriticalCell V m) :
    K.morseBoundary V R m c τ = ∑ᶠ σ, c σ * K.discreteMorseBoundaryCoeff V R σ τ := by
  let := Fintype.ofFinite (K.FieldCriticalCell V (m + 1))
  rw [lmap_apply_sum, finsum_eq_sum_of_fintype]; simp

@[simp, grind =] theorem morseCoboundaryCell_apply {m : ℕ} (τ : K.FieldCriticalCell V m)
    (σ : K.FieldCriticalCell V (m + 1)) : K.morseCoboundaryCell V R τ σ =
      K.discreteMorseBoundaryCoeff V R σ τ := by simp [morseCoboundaryCell, finsum_single]

@[simp, grind =] theorem morseCoboundary_single_apply {m : ℕ} (τ : K.FieldCriticalCell V m) (r : R)
    (σ : K.FieldCriticalCell V (m + 1)) : K.morseCoboundary V R m (single τ r) σ =
      r * K.discreteMorseBoundaryCoeff V R σ τ := by simp [morseCoboundary_def]

theorem morseCoboundary_single_one_apply {m : ℕ} (τ : K.FieldCriticalCell V m)
    (σ : K.FieldCriticalCell V (m + 1)) :
    K.morseCoboundary V R m (single τ 1) σ = K.discreteMorseBoundaryCoeff V R σ τ := by simp

theorem morseCoboundary_apply (m : ℕ) (c : K.DiscreteMorseChain V R m)
    (σ : K.FieldCriticalCell V (m + 1)) :
    K.morseCoboundary V R m c σ = ∑ᶠ τ, c τ * K.discreteMorseBoundaryCoeff V R σ τ := by
  let := Fintype.ofFinite (K.FieldCriticalCell V m); rw [lmap_apply_sum,
    finsum_eq_sum_of_fintype]; simp
end CoeffsAndMaps
@[grind =] theorem intCast_morseBoundaryCoeff [Finite ι] {V : Set K.FacePair}
    (hV : K.IsGradientVectorField V) (R : Type v) [Ring R] {m : ℕ}
    (σ : K.FieldCriticalCell V (m + 1)) (τ : K.FieldCriticalCell V m) :
    (K.discreteMorseBoundaryCoeff V ℤ σ τ : R) = K.discreteMorseBoundaryCoeff V R σ τ := by
  have := hV.finite_stepTrajectory σ.val τ.val; let :=
      Fintype.ofFinite (K.StepTrajectory V σ.val τ.val)
  rw [K.discreteMorseBoundaryCoeff_eq_sum V ℤ σ τ, K.discreteMorseBoundaryCoeff_eq_sum V R σ τ,
    Int.cast_sum]
  exact Finset.sum_congr rfl fun P _ ↦ P.intCast_intWeight R

/-- Discrete Morse boundary coefficients commute with every element of any unital ring `R`. -/
theorem commute_morseBoundaryCoeff [Finite ι] {V : Set K.FacePair} (hV : K.IsGradientVectorField V)
    (R : Type v) [Ring R] {m : ℕ} (σ : K.FieldCriticalCell V (m +
      1)) (τ : K.FieldCriticalCell V m) (r : R) :
    Commute (K.discreteMorseBoundaryCoeff V R σ τ) r :=
  K.intCast_morseBoundaryCoeff hV R σ τ ▸ Int.cast_commute _ r

@[simp, grind =] theorem discreteMorseBoundaryCoeff_empty (R : Type v) [Ring R] {m : ℕ}
    (σ : K.FieldCriticalCell ∅ (m + 1)) (τ : K.FieldCriticalCell ∅ m) :
    K.discreteMorseBoundaryCoeff ∅ R σ τ = σ.val.incidence R τ.val := by
  rw [discreteMorseBoundaryCoeff_def]; by_cases hs : τ.val.val.val ⊆ σ.val.val.val
  · rw [finsum_eq_single _ (.single σ.val τ.val hs id) fun ⟨_, i, _, _⟩ hp ↦ absurd
      (by cases i <;> first | rfl | contradiction) hp, StepTrajectory.weight_single]
  · have : IsEmpty (K.StepTrajectory ∅ σ.val τ.val) :=
      ⟨fun ⟨_, i, hsub, _⟩ ↦ by cases i with | nil => exact hs hsub | cons => contradiction⟩
    rw [finsum_of_isEmpty, σ.val.incidence_eq_zero_of_not_subset R hs]

/-! ### 2. Forman gradient flow stabilization and `∂² = 0`, `δ² = 0` -/
section FlowDefs
variable (V : Set K.FacePair) (R : Type v) [Ring R]
/-- Forman's pairing homotopy `V_q` on a single `q`-cell `α`. -/
@[expose] def morseHomotopyCell {q : ℕ} (α : K.RealizationCell q) :
    OrderedSimplicialChain K R (q + 1) :=
  ∑ᶠ p : {β : K.RealizationCell (q +
      1) // (α.val, β.val) ∈ V}, (-p.val.incidence R α) • single p.val 1

/-- Forman's `R`-linear pairing homotopy operator `V_q : C_q(K; R) →ₗ[R] C_{q + 1}(K; R)`. -/
@[expose] def morseHomotopy (q : ℕ) : OrderedSimplicialChain K R q →ₗ[R]
    OrderedSimplicialChain K R (q + 1) := linearCombination R (K.morseHomotopyCell V R (q := q))

/-- Forman's discrete gradient flow chain endomorphism `Φ_q` on `C_q(K; R)`. -/
@[expose] def morseFlowMap :
    (q : ℕ) → OrderedSimplicialChain K R q →ₗ[R] OrderedSimplicialChain K R q
  | 0 => LinearMap.id + (boundary R 0).comp (K.morseHomotopy V R 0)
  | m + 1 => LinearMap.id + (boundary R (m + 1)).comp (K.morseHomotopy V R (m + 1)) +
      (K.morseHomotopy V R m).comp (boundary R m)

/-- Forman's discrete gradient flow operator commutes with the simplicial boundary. -/
theorem boundary_comp_morseFlowMap (m : ℕ) : (boundary R m).comp (K.morseFlowMap V R (m + 1)) =
    (K.morseFlowMap V R m).comp (boundary R m) := by
  cases m <;> simp only [morseFlowMap, comp_add, add_comp, comp_id, id_comp, ← comp_assoc,
    boundary_boundary, zero_comp, add_zero]
  rw [comp_assoc, comp_assoc, boundary_boundary, comp_zero, add_zero]

private theorem bd_comp_flowMap_pow (m : ℕ) : ∀ n : ℕ,
    (boundary R m).comp (K.morseFlowMap V R (m + 1) ^ n) =
      (K.morseFlowMap V R m ^ n).comp (boundary R m)
  | 0 => by ext; simp | n + 1 => by
    rw [pow_succ', pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← comp_assoc,
      K.boundary_comp_morseFlowMap, comp_assoc, bd_comp_flowMap_pow m n, comp_assoc]

private def flowHtpy (q : ℕ) :
    ℕ → OrderedSimplicialChain K R q →ₗ[R] OrderedSimplicialChain K R (q + 1)
  | 0 => 0 | n + 1 => (K.morseFlowMap V R (q + 1) ^ n).comp (K.morseHomotopy V R q) + flowHtpy q n

private def prevHtpy : (q : ℕ) → ℕ → K.OrderedPrevChain R q →ₗ[R] OrderedSimplicialChain K R q
  | 0, _ => 0 | m + 1, n => K.flowHtpy V R m n

private theorem flowMap_pow_sub_id : ∀ (n q : ℕ), K.morseFlowMap V R q ^ n - LinearMap.id =
    (boundary R q).comp (K.flowHtpy V R q n) +
      (K.prevHtpy V R q n).comp (K.orderedOutBoundary R q)
  | 0, q => by cases q <;> refine LinearMap.ext fun _ ↦ ?_ <;>
      simp only [pow_zero, Module.End.one_eq_id, flowHtpy, prevHtpy, sub_self, comp_zero,
        LinearMap.zero_apply, zero_add] <;> rfl
  | n + 1, q => by
    rw [show K.morseFlowMap V R q ^ (n + 1) - LinearMap.id =
        (K.morseFlowMap V R q ^ n).comp (K.morseFlowMap V R q - LinearMap.id) +
          (K.morseFlowMap V R q ^ n - LinearMap.id) from by
        ext x; simp [pow_succ, mul_apply_eq_comp], flowMap_pow_sub_id n q]
    cases q with
    | zero =>
      rw [show K.morseFlowMap V R 0 - LinearMap.id = (boundary R 0).comp (K.morseHomotopy V R 0)
        from add_sub_cancel_left _ _, ← comp_assoc, ← K.bd_comp_flowMap_pow, comp_assoc]
      simp [prevHtpy, flowHtpy, comp_add]
    | succ m =>
      have h1 : (K.prevHtpy V R (m + 1) n).comp (K.orderedOutBoundary R (m + 1)) =
          (K.flowHtpy V R m n).comp (boundary R m) := rfl
      have h2 : (K.prevHtpy V R (m + 1) (n + 1)).comp (K.orderedOutBoundary R (m + 1)) =
          (K.flowHtpy V R m (n + 1)).comp (boundary R m) := rfl
      rw [h1, h2, show K.morseFlowMap V R (m + 1) - LinearMap.id = (boundary R (m + 1)).comp
          (K.morseHomotopy V R (m + 1)) + (K.morseHomotopy V R m).comp (boundary R m) from by
          rw [morseFlowMap, add_assoc, add_sub_cancel_left], comp_add, ← comp_assoc,
        ← K.bd_comp_flowMap_pow, comp_assoc, flowHtpy, flowHtpy, comp_add, add_comp]
      simp only [comp_assoc]; abel

/-- Forman's flow-lifting image of a critical `q`-cell `σ` in `C_q(K; R)`. -/
@[expose] def morseFlowInclusionCell : {q : ℕ} → K.FieldCriticalCell V q →
  OrderedSimplicialChain K R q
  | 0, σ => single σ.val 1 | k + 1, σ => ∑ᶠ β : K.RealizationCell (k + 1),
      (∑ᶠ P : K.Trajectory V σ.val β, P.weight R) • single β 1

/-- Forman's flow-lifting inclusion `ι_q : C_q^V(K; R) →ₗ[R] C_q(K; R)`. -/
@[expose] def morseFlowInclusion (q : ℕ)
  : K.DiscreteMorseChain V R q →ₗ[R] OrderedSimplicialChain K R q :=
  linearCombination R (K.morseFlowInclusionCell V R (q := q))

@[simp, grind =] theorem morseFlowInclusion_single_one_zero (σ : K.FieldCriticalCell V 0) :
    K.morseFlowInclusion V R 0 (single σ 1) = single σ.val 1 := by
  rw [morseFlowInclusion, linearCombination_single, one_smul, morseFlowInclusionCell]
end FlowDefs

section FiniteFlow
variable [Finite ι] {V : Set K.FacePair} (R : Type v) [Ring R]
theorem morseFlowInclusion_single_succ_apply {k : ℕ} (σ : K.FieldCriticalCell V (k + 1)) (r : R)
    (β : K.RealizationCell (k + 1)) : K.morseFlowInclusion V R (k + 1) (single σ r) β =
      r * ∑ᶠ P : K.Trajectory V σ.val β, P.weight R := by
  simp [morseFlowInclusion, morseFlowInclusionCell, finsum_single]

@[simp, grind =] theorem morseRestrict_comp_morseFlowInclusion (q : ℕ) :
    (K.morseRestrict V R q).comp (K.morseFlowInclusion V R q) = LinearMap.id := by
  refine lmap_ext fun σ τ ↦ ?_; simp only [coe_comp, Function.comp_apply, LinearMap.id_apply,
    morseRestrict_apply]; cases q with
  | zero =>
    rw [morseFlowInclusion_single_one_zero]; by_cases h : σ = τ; · subst h; simp
    simp [h, Finsupp.single_eq_of_ne fun e : τ.val = σ.val ↦ h (Subtype.ext e.symm)]
  | succ k =>
    rw [K.morseFlowInclusion_single_succ_apply R σ 1 τ.val, one_mul]; by_cases h : σ = τ
    · subst h; have := Trajectory.subsingleton_of_isCritical_right (V := V) σ.property
      rw [finsum_eq_single _ .nil fun P hne ↦ absurd (Subsingleton.elim P .nil) hne]; simp
    · have := Trajectory.isEmpty_of_isCritical_right (V := V) (fun e ↦ h (Subtype.ext e)) τ.property
      simp [h, finsum_of_isEmpty]

private theorem eq_of_incl_comp {X : Type*} {q : ℕ}
    {f g : (X →₀ R) →ₗ[R] K.DiscreteMorseChain V R q}
    (h : (K.morseFlowInclusion V R q).comp f = (K.morseFlowInclusion V R q).comp g) : f = g := by
  simpa [← comp_assoc, K.morseRestrict_comp_morseFlowInclusion] using
    congrArg (K.morseRestrict V R q).comp h

private theorem htpy_apply {q : ℕ} (c : OrderedSimplicialChain K R q)
    (β : K.RealizationCell (q +
        1)) [DecidablePred fun α : K.RealizationCell q ↦ (α.val, β.val) ∈ V] :
    K.morseHomotopy V R q c β =
      ∑ᶠ α : K.RealizationCell q, if (α.val, β.val) ∈ V then c α * (-β.incidence R α) else 0 := by
  classical
  let := Fintype.ofFinite (K.RealizationCell q)
  rw [lmap_apply_sum, finsum_eq_sum_of_fintype]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  let := Fintype.ofFinite {β' : K.RealizationCell (q + 1) // (α.val, β'.val) ∈ V}
  rw [morseHomotopy, linearCombination_single, one_smul, morseHomotopyCell,
    finsum_eq_sum_of_fintype, sum_apply]; split_ifs with hp
  · rw [Finset.sum_eq_single ⟨β, hp⟩] <;> simp +contextual
  · exact mul_eq_zero_of_right _ <| Finset.sum_eq_zero fun p _ ↦ by
      simp [Finsupp.single_eq_of_ne fun e : β = p.val ↦ hp (e ▸ p.property)]

private theorem htpy_eq_zero {q : ℕ} {c : OrderedSimplicialChain K R q}
    (hc : ∀ (α : K.RealizationCell q) (η : Face K), (α.val, η) ∈ V → c α = 0) :
    K.morseHomotopy V R q c = 0 := by
  classical
  ext β; rw [K.htpy_apply R]
  exact finsum_eq_zero_of_forall_eq_zero fun α ↦ by split_ifs with hp <;> simp [hc α β.val, hp]

private theorem htpy_apply_mem (hV : K.IsDiscreteVectorField V) {q : ℕ}
    (c : OrderedSimplicialChain K R q) {α : K.RealizationCell q} {β : K.RealizationCell (q + 1)}
    (hp : (α.val, β.val) ∈ V) : K.morseHomotopy V R q c β = c α * (-β.incidence R α) := by
  classical
  rw [K.htpy_apply R, finsum_eq_single _ α]; · simp [hp]
  exact fun _ hne ↦ ite_eq_right fun hp' ↦ hne (Subtype.ext (hV.eq_of_mem_right hp' hp))

private theorem htpy_apply_notMem {q : ℕ} (c : OrderedSimplicialChain K R q)
    {β : K.RealizationCell (q + 1)} (hnot : ∀ α : Face K, (α, β.val) ∉ V) :
    K.morseHomotopy V R q c β = 0 := by
  classical
  rw [K.htpy_apply R]; exact finsum_eq_zero_of_forall_eq_zero fun α ↦ by simp [hnot α.val]

/-- Every chain in the image of `morseFlowInclusion` vanishes at every lower-paired `q`-cell. -/
theorem morseFlowInclusion_apply_eq_zero_of_mem_left (hV : K.IsDiscreteVectorField V) {q : ℕ}
    (c : K.DiscreteMorseChain V R q) {α : K.RealizationCell q} {β : Face K} (hp : (α.val, β) ∈ V) :
    K.morseFlowInclusion V R q c α = 0 := by
  refine Finsupp.induction_linear c (by simp) (fun _ _ hx hy ↦ by simp [hx, hy]) fun σ r ↦ ?_
  cases q with
  | zero => rw [show single σ r = r • single σ (1 : R) by simp, map_smul,
      morseFlowInclusion_single_one_zero, smul_apply, smul_eq_mul,
      Finsupp.single_eq_of_ne fun e : α = σ.val ↦ σ.property.not_mem_left (e ▸ hp), mul_zero]
  | succ k => rw [K.morseFlowInclusion_single_succ_apply R σ r α, @finsum_of_isEmpty _ _ _
      ⟨fun P ↦ σ.property.not_mem_left ((P.eq_of_mem_left_right hV hp).symm ▸ hp)⟩, mul_zero]

private theorem exists_coTraj (hV : K.IsDiscreteVectorField V) {q : ℕ} :
    ∀ {n : ℕ} {c : OrderedSimplicialChain K R q} {γ : K.RealizationCell q} {η : Face K},
      (γ.val, η) ∈ V → (K.morseFlowMap V R q ^ n) c γ ≠ 0 →
        ∃ (α : K.RealizationCell q) (Q : K.CoTrajectory V γ α), Q.length = n
  | 0, _, γ, _, _, _ => ⟨γ, .nil, rfl⟩
  | n + 1, c, γ, η, hγη, hne => by
    classical
    let := Fintype.ofFinite (K.RealizationCell (q + 1)); rw [pow_succ', mul_apply_eq_comp] at hne
    let d := (K.morseFlowMap V R q ^ n) c
    let η' : K.RealizationCell (q + 1) :=
        ⟨η, (hV.card_snd_of_mem hγη).trans (congrArg (· + 1) γ.property)⟩
    have hprev : K.morseFlowMap V R q d γ = d γ + boundary R q (K.morseHomotopy V R q d) γ := by
      cases q with | zero => rfl | succ m =>
        simp [morseFlowMap, K.htpy_apply_notMem R _ fun _ ↦ hV.not_mem_right_of_mem_left hγη]
    rw [hprev, K.bd_apply_sum R q, ← Finset.add_sum_erase _ _ (Finset.mem_univ η'),
      K.htpy_apply_mem R hV d hγη, mul_assoc, neg_mul,
      η'.incidence_mul_self_of_subset R (hV.subset_of_mem hγη), mul_neg_one, ← add_assoc,
      add_neg_cancel, zero_add] at hne
    obtain ⟨β, hβmem, hβne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨α₀, hαβ⟩ : ∃ α : Face K, (α, β.val) ∈ V := by
      by_contra! hno; exact hβne (by rw [K.htpy_apply_notMem R d hno, zero_mul])
    let α₁ : K.RealizationCell q :=
      ⟨α₀, by have := hV.card_snd_of_mem hαβ; have := β.property; omega⟩
    rw [K.htpy_apply_mem R hV d (show (α₁.val, β.val) ∈ V from hαβ)] at hβne
    obtain ⟨α, Q₂, hQ₂⟩ := exists_coTraj hV hαβ fun h0 ↦ hβne (by rw [h0, zero_mul, zero_mul])
    exact ⟨α, .cons β (by
        by_contra hns; exact hβne (by rw [β.incidence_eq_zero_of_not_subset R hns, mul_zero]))
      (fun hγβ ↦ (Finset.mem_erase.mp hβmem).1 (Subtype.ext (hV.eq_of_mem_left hγβ hγη)))
      hαβ Q₂, by simp [hQ₂]⟩

private theorem exists_traj_upper (hV : K.IsDiscreteVectorField V) {k : ℕ} :
    ∀ {n : ℕ} {u : OrderedSimplicialChain K R (k + 1)},
      (∀ x : K.RealizationCell (k + 1), (∀ δ : Face K, (δ, x.val) ∉ V) → u x = 0) →
      ∀ {β : K.RealizationCell (k + 1)}, (K.morseFlowMap V R (k + 1) ^ n) u β ≠ 0 →
        ∃ x : K.RealizationCell (k + 1), u x ≠ 0 ∧ ∃ P : K.Trajectory V x β, P.length = n
  | 0, _, _, β, hne => ⟨β, by simpa using hne, .nil, rfl⟩
  | n + 1, u, hu, β, hne => by
    classical
    let := Fintype.ofFinite (K.RealizationCell (k + 1)); rw [pow_succ, mul_apply_eq_comp] at hne
    have hv0 := K.htpy_eq_zero R fun x _ hη ↦ hu x fun _ ↦ hV.not_mem_right_of_mem_left hη
    have hphi y : K.morseFlowMap V R (k + 1) u y =
        u y + K.morseHomotopy V R k (boundary R k u) y := by simp [morseFlowMap, hv0]
    have hu' y (hy : ∀ δ : Face K, (δ, y.val) ∉ V) : K.morseFlowMap V R (k + 1) u y = 0 := by
      rw [hphi y, hu y hy, K.htpy_apply_notMem R _ hy, add_zero]
    obtain ⟨y, hyne, P₂, hP₂⟩ := exists_traj_upper hV hu' hne
    obtain ⟨δ₀, hδy⟩ : ∃ δ : Face K, (δ, y.val) ∈ V := by by_contra! hno; exact hyne (hu' y hno)
    let α : K.RealizationCell k :=
      ⟨δ₀, by have := hV.card_snd_of_mem hδy; have := y.property; omega⟩
    rw [hphi y, K.htpy_apply_mem R hV _ (show (α.val, y.val) ∈ V from hδy), K.bd_apply_sum R k,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ y), add_mul, ← add_assoc, mul_assoc, mul_neg,
      y.incidence_mul_self_of_subset R (hV.subset_of_mem hδy), mul_neg_one, add_neg_cancel,
      zero_add, Finset.sum_mul] at hyne
    obtain ⟨x, hxmem, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hyne
    exact ⟨x, fun h0 ↦ hxne (by rw [h0, zero_mul, zero_mul]), .consCell α
      (by by_contra hns; rw [x.incidence_eq_zero_of_not_subset R hns] at hxne; simp at hxne)
      (fun hαx ↦ (Finset.mem_erase.mp hxmem).1 (Subtype.ext (hV.eq_of_mem_left hαx hδy)))
      hδy P₂, by simp [hP₂]⟩

/-- For `n ≥ |C_q(K)|`, `morseFlowMap ^ n` vanishes on all lower-paired `q`-cells. -/
theorem morseFlowMap_pow_apply_eq_zero_of_mem_left (hV : K.IsGradientVectorField V) {q n : ℕ}
    (hn : Nat.card (K.RealizationCell q) ≤ n) (c : OrderedSimplicialChain K R q)
    {γ : K.RealizationCell q} {η : Face K} (hγη : (γ.val, η) ∈ V) :
    (K.morseFlowMap V R q ^ n) c γ = 0 := by
  let := Fintype.ofFinite (K.RealizationCell q); by_contra hne
  obtain ⟨_, Q, hQ⟩ := K.exists_coTraj R hV.1 hγη hne
  have := hV.length_coTrajectory_lt_card Q; rw [Nat.card_eq_fintype_card] at hn; omega

/-- The simplicial boundary of a flow-lifted chain vanishes at every lower-paired cell. -/
theorem boundary_morseFlowInclusion_apply_eq_zero_of_mem (hV : K.IsGradientVectorField V) {m : ℕ}
    (c : K.DiscreteMorseChain V R (m +
      1)) {α : K.RealizationCell m} {β : Face K} (hp : (α.val, β) ∈ V) :
    boundary R m (K.morseFlowInclusion V R (m + 1) c) α = 0 := by
  classical
  let := Fintype.ofFinite (K.RealizationCell (m + 1))
  refine Finsupp.induction_linear c (by simp) (fun _ _ hx hy ↦ by simp [hx, hy]) fun σ r ↦ ?_
  suffices h1 : boundary R m (K.morseFlowInclusion V R (m + 1) (single σ 1)) α = 0 by
    rw [show single σ r = r • single σ (1 : R) by simp, map_smul, map_smul, smul_apply,
      smul_eq_mul, h1, mul_zero]
  let β' : K.RealizationCell (m + 1) :=
      ⟨β, (hV.1.card_snd_of_mem hp).trans (congrArg (· + 1) α.property)⟩
  have hp' : (α.val, β'.val) ∈ V := hp
  let _ : ∀ γ, Fintype (K.Trajectory V σ.val γ) :=
    fun γ ↦ @Fintype.ofFinite _ (hV.finite_trajectory σ.val γ)
  rw [K.bd_apply_sum R m, ← Finset.add_sum_erase _ _ (Finset.mem_univ β')]
  simp_rw [K.morseFlowInclusion_single_succ_apply R σ 1, one_mul, finsum_eq_sum_of_fintype,
    Finset.sum_mul]
  rw [← Finset.sum_filter_of_ne (s := Finset.univ.erase β') (p := fun γ ↦ α.val.val ⊆ γ.val.val)
    fun γ _ hne ↦ by by_contra hns; exact hne (Finset.sum_eq_zero fun _ _ ↦ by
      rw [γ.incidence_eq_zero_of_not_subset R hns, mul_zero]), add_eq_zero_iff_eq_neg]
  simp_rw [← Finset.sum_neg_distrib]; symm
  refine (Finset.sum_sigma ((Finset.univ.erase β').filter fun γ ↦ α.val.val ⊆ γ.val.val)
    (fun γ ↦ (Finset.univ : Finset (K.Trajectory V σ.val γ)))
    (fun s ↦ -(s.2.weight R * s.1.incidence R α))).symm.trans (Finset.sum_bij (fun s hs ↦
      s.2.snoc α.val (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).1).2
        (s.1.property.trans (congrArg (· + 1) α.property.symm)) (fun hαγ ↦ (Finset.mem_erase.mp
          (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).1).1).1
          (Subtype.ext (hV.1.eq_of_mem_left hαγ hp'))) hp') (fun _ _ ↦ Finset.mem_univ _)
    (fun ⟨γ₁, P₁⟩ _ ⟨γ₂, P₂⟩ _ heq ↦ by
      have hup := (K.snoc_upper_steps P₁ _ _ _ _).1.symm.trans
        ((congrArg Trajectory.upperCells heq).trans (K.snoc_upper_steps P₂ _ _ _ _).1)
      have hγ : γ₁ = γ₂ := by
        simpa [List.getLast?_eq_getLast_of_ne_nil P₁.upperCells_ne_nil,
          List.getLast?_eq_getLast_of_ne_nil P₂.upperCells_ne_nil] using
          congrArg List.getLast? (List.append_cancel_right hup)
      subst hγ; refine Sigma.ext rfl (heq_of_eq (Trajectory.ext_stepPairs ?_))
      exact List.append_cancel_right <| (K.snoc_upper_steps P₁ _ _ _ _).2.symm.trans
        ((congrArg Trajectory.stepPairs heq).trans (K.snoc_upper_steps P₂ _ _ _ _).2))
    (fun Q _ ↦ by
      obtain ⟨γ, hγ, hs, P, rfl⟩ :=
          traj_snoc_of_ne hV hp' (fun e ↦ σ.property.not_mem_right (e ▸ hp')) Q
      exact ⟨⟨γ, P⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hγ, Finset.mem_univ _⟩, hs⟩, Finset.mem_univ _⟩, rfl⟩)
    fun ⟨γ, P⟩ _ ↦ by rw [Trajectory.weight_snoc, mul_assoc, neg_mul, mul_assoc,
      β'.incidence_mul_self_of_subset R (hV.1.subset_of_mem hp'), mul_one, mul_neg])

theorem morseFlowMap_comp_morseFlowInclusion (hV : K.IsGradientVectorField V) (q : ℕ) :
    (K.morseFlowMap V R q).comp (K.morseFlowInclusion V R q) = K.morseFlowInclusion V R q := by
  refine LinearMap.ext fun c ↦ ?_
  have hv1 := K.htpy_eq_zero R fun _ _ hp ↦
    K.morseFlowInclusion_apply_eq_zero_of_mem_left R hV.1 c hp
  cases q with | zero => simp [morseFlowMap, hv1] | succ m =>
    simp [morseFlowMap, hv1, K.htpy_eq_zero R fun _ _ hp ↦
      K.boundary_morseFlowInclusion_apply_eq_zero_of_mem R hV c hp]

private theorem flowMap_pow_incl (hV : K.IsGradientVectorField V) (q n : ℕ)
    (c : K.DiscreteMorseChain V R q) : (K.morseFlowMap V R q ^ n) (K.morseFlowInclusion V R q c) =
      K.morseFlowInclusion V R q c := (pow_apply_eq_iterate _ _ _).trans <|
  Function.iterate_fixed (congr_fun (K.morseFlowMap_comp_morseFlowInclusion R hV q) c) n

private theorem flowMap_pow_eq_incl (hV : K.IsGradientVectorField V) {q n : ℕ}
    (hn : Nat.card (K.RealizationCell q) ≤ n) {z : OrderedSimplicialChain K R q}
    (hz : ∀ (γ : K.RealizationCell q) (η : Face K), (γ.val, η) ∈ V → z γ = 0) :
    (K.morseFlowMap V R q ^ n) z = K.morseFlowInclusion V R q (K.morseRestrict V R q z) := by
  let w := K.morseFlowInclusion V R q (K.morseRestrict V R q z); let u := z - w
  suffices hu0 : (K.morseFlowMap V R q ^ n) u = 0 by
    rwa [map_sub, K.flowMap_pow_incl R hV q n, sub_eq_zero] at hu0
  have hup : ∀ x : K.RealizationCell q, (∀ δ : Face K, (δ, x.val) ∉ V) → u x = 0 := fun x hx ↦ by
    dsimp only [u, w]; rw [sub_apply]; by_cases hlow : ∃ η : Face K, (x.val, η) ∈ V
    · obtain ⟨η, hη⟩ := hlow; rw [hz x η hη,
        K.morseFlowInclusion_apply_eq_zero_of_mem_left R hV.1 _ hη, sub_zero]
    · push Not at hlow
      simpa only [sub_eq_zero, coe_comp, Function.comp_apply, LinearMap.id_apply,
        morseRestrict_apply] using (congrArg (fun f ↦ f (K.morseRestrict V R q z) ⟨x, hlow, hx⟩)
          (K.morseRestrict_comp_morseFlowInclusion R q)).symm
  cases q with
  | zero => rw [show u = 0 from Finsupp.ext fun x ↦ hup x fun δ hδ ↦ by
      have := Finset.Nonempty.card_pos (K.isRelLowerSet_faces.prop_of_mem δ.property)
      have := hV.1.card_snd_of_mem hδ; have := x.property; omega, map_zero]
  | succ k =>
    let := Fintype.ofFinite (K.RealizationCell (k + 1)); ext β
    simp only [FunLike.coe_zero, Pi.zero_apply]; by_contra hne
    obtain ⟨_, _, P, hP⟩ := K.exists_traj_upper R hV.1 hup hne
    have := hV.length_lt_card P; rw [Nat.card_eq_fintype_card] at hn; omega

/-- Forman's flow-lifting inclusion is a chain map: `∂_m ∘ ι_{m + 1} = ι_m ∘ ∂_m^V`. -/
theorem boundary_comp_morseFlowInclusion (hV : K.IsGradientVectorField V) (m : ℕ) :
    (boundary R m).comp (K.morseFlowInclusion V R (m + 1)) =
      (K.morseFlowInclusion V R m).comp (K.morseBoundary V R m) := by
  classical
  let := Fintype.ofFinite (K.RealizationCell (m + 1))
  refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp only [coe_comp, Function.comp_apply, lsingle_apply]
  have hb := congr_fun (K.bd_comp_flowMap_pow V R m (Nat.card (K.RealizationCell m)))
    (K.morseFlowInclusion V R (m + 1) (single σ 1))
  simp only [coe_comp, Function.comp_apply, K.flowMap_pow_incl R hV] at hb
  rw [hb, K.flowMap_pow_eq_incl R hV le_rfl
    (fun _ _ hp ↦ K.boundary_morseFlowInclusion_apply_eq_zero_of_mem R hV _ hp)]
  congr 1; ext τ; rw [morseRestrict_apply, morseBoundary_single_one, morseBoundaryCell_apply,
    discreteMorseBoundaryCoeff_def, K.bd_apply_sum R m]
  let := @Fintype.ofFinite _ (hV.finite_stepTrajectory σ.val τ.val)
  let _ := fun β ↦ @Fintype.ofFinite _ (hV.finite_trajectory σ.val β)
  rw [finsum_eq_sum_of_fintype,
    ← Finset.sum_fiberwise_of_maps_to (g := StepTrajectory.lastUpper) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [K.morseFlowInclusion_single_succ_apply R σ 1 β, one_mul, finsum_eq_sum_of_fintype]
  by_cases hs : τ.val.val.val ⊆ β.val.val
  · rw [Finset.sum_mul]; exact Finset.sum_bij (fun P _ ↦ ⟨β, P, hs, τ.property.not_mem_left⟩)
      (fun _ _ ↦ by simp) (fun _ _ _ _ h ↦ by injection h) (fun ⟨_, P, _, _⟩ hS ↦ by
        cases (Finset.mem_filter.mp hS).2; exact ⟨P, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl
  · rw [β.incidence_eq_zero_of_not_subset R hs, mul_zero]; symm
    exact Finset.sum_eq_zero fun S hS ↦ absurd ((Finset.mem_filter.mp hS).2 ▸ S.subset_last) hs

private theorem trMap_morseBd (hV : K.IsGradientVectorField V) (m : ℕ) :
    trMap R (K.morseBoundary V ℤ m) = K.morseCoboundary V R m := lmap_ext fun τ σ ↦ by
  rw [trMap_single, one_mul, morseCoboundary_single_one, morseCoboundaryCell_apply,
    morseBoundary_single_one, morseBoundaryCell_apply, K.intCast_morseBoundaryCoeff hV R σ τ]

@[grind =] theorem morseBoundary_comp_morseBoundary (hV : K.IsGradientVectorField V) (m : ℕ) :
    (K.morseBoundary V R m).comp (K.morseBoundary V R (m + 1)) = 0 := K.eq_of_incl_comp R <| by
  rw [comp_zero, ← comp_assoc, ← K.boundary_comp_morseFlowInclusion R hV m, comp_assoc,
    ← K.boundary_comp_morseFlowInclusion R hV (m + 1), ← comp_assoc, boundary_boundary, zero_comp]

@[grind =] theorem morseOutBoundary_comp_morseBoundary (hV : K.IsGradientVectorField V) :
    (q : ℕ) → (K.morseOutBoundary V R q).comp (K.morseBoundary V R q) = 0
  | 0 => rfl | m + 1 => K.morseBoundary_comp_morseBoundary R hV m

theorem morseBoundary_le_ker_morseOutBoundary (hV : K.IsGradientVectorField V) (q : ℕ) :
    range (K.morseBoundary V R q) ≤ ker (K.morseOutBoundary V R q) :=
  range_le_ker_iff.mpr (K.morseOutBoundary_comp_morseBoundary R hV q)

@[grind =] theorem morseCoboundary_comp_morseCoboundary (hV : K.IsGradientVectorField V)
    (m : ℕ) : (K.morseCoboundary V R (m + 1)).comp (K.morseCoboundary V R m) = 0 := by
  rw [← K.trMap_morseBd R hV m, ← K.trMap_morseBd R hV (m + 1), ← trMap_comp,
    K.morseBoundary_comp_morseBoundary ℤ hV m, map_zero]

@[grind =] theorem morseCoboundary_comp_morseInCoboundary (hV : K.IsGradientVectorField V) :
    (q : ℕ) → (K.morseCoboundary V R q).comp (K.morseInCoboundary V R q) = 0
  | 0 => comp_zero _ | m + 1 => K.morseCoboundary_comp_morseCoboundary R hV m

theorem morseInCoboundary_le_ker_morseCoboundary (hV : K.IsGradientVectorField V) (q : ℕ) :
    range (K.morseInCoboundary V R q) ≤ ker (K.morseCoboundary V R q) :=
  range_le_ker_iff.mpr (K.morseCoboundary_comp_morseInCoboundary R hV q)
end FiniteFlow
end MorseOperators

/-! ### 3. Discrete Morse complexes and homology/cohomology isomorphisms -/
section HomologyEquiv
private def scHomologyEquiv {R : Type v} [Ring R] {c : ComplexShape ℕ}
    (C : HomologicalComplex (ModuleCat.{max u v} R) c) (i j k : ℕ) (hi : c.prev j = i)
    (hk : c.next j = k) {X₀ X₂ : Type*} (d₀ : (X₀ →₀ R) →ₗ[R] C.X j) (d₁ : C.X j →ₗ[R] (X₂ →₀ R))
    (hker : (C.d j k).hom.ker = ker d₁) (hrng : range (C.d i j).hom = range d₀) :
    (C.homology j : Type (max u v)) ≃ₗ[R] (ker d₁ ⧸ (range d₀).comap (ker d₁).subtype) :=
  ((ShortComplex.homologyMapIso (C.isoSc' i j k hi hk)).trans
    (C.sc' i j k).moduleCatHomologyIso).toLinearEquiv.trans <|
    Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hker) <| by
      ext ⟨y, hy⟩; simp only [Submodule.mem_map, Submodule.mem_comap, ← hrng, mem_range]
      exact ⟨fun ⟨_, ⟨w, hw⟩, hxy⟩ ↦ ⟨w, (congrArg (·.val) hw).trans (congrArg (·.val) hxy)⟩,
        fun ⟨w, hw⟩ ↦ ⟨⟨y, hker ▸ hy⟩, ⟨w, Subtype.ext hw⟩, rfl⟩⟩

private def kerMap {R : Type v} [Ring R] {U V U₁ V₁ : Type*} {dU : (U →₀ R) →ₗ[R] (U₁ →₀ R)}
    {dV : (V →₀ R) →ₗ[R] (V₁ →₀ R)} (φ : (U →₀ R) →ₗ[R] (V →₀ R))
    (φ₁ : (U₁ →₀ R) →ₗ[R] (V₁ →₀ R)) (hφ : dV.comp φ = φ₁.comp dU) : ker dU →ₗ[R] ker dV where
  toFun x := ⟨φ x.val, mem_ker.mpr <| by simpa [mem_ker.mp x.property] using congr_fun hφ x.val⟩
  map_add' _ _ := Subtype.ext (map_add φ _ _); map_smul' _ _ := Subtype.ext (map_smul φ _ _)

private def retractEquiv {R : Type v} [Ring R] {XA XB XA₀ XA₁ XB₀ XB₁ : Type*}
    {dA₀ : (XA₀ →₀ R) →ₗ[R] (XA →₀ R)} {dA₁ : (XA →₀ R) →ₗ[R] (XA₁ →₀ R)}
    {dB₀ : (XB₀ →₀ R) →ₗ[R] (XB →₀ R)} {dB₁ : (XB →₀ R) →ₗ[R] (XB₁ →₀ R)}
    (f : (XA →₀ R) →ₗ[R] (XB →₀ R)) (g : (XB →₀ R) →ₗ[R] (XA →₀ R))
    {f₀ : (XA₀ →₀ R) →ₗ[R] (XB₀ →₀ R)} {g₀ : (XB₀ →₀ R) →ₗ[R] (XA₀ →₀ R)}
    {f₁ : (XA₁ →₀ R) →ₗ[R] (XB₁ →₀ R)} {g₁ : (XB₁ →₀ R) →ₗ[R] (XA₁ →₀ R)}
    (hA : (XA →₀ R) →ₗ[R] (XA₀ →₀ R)) (hA₁ : (XA₁ →₀ R) →ₗ[R] (XA →₀ R))
    (hf1 : dB₁.comp f = f₁.comp dA₁) (hg1 : dA₁.comp g = g₁.comp dB₁)
    (hf0 : f.comp dA₀ = dB₀.comp f₀) (hg0 : g.comp dB₀ = dA₀.comp g₀)
    (hgf : g.comp f - LinearMap.id = dA₀.comp hA + hA₁.comp dA₁) (hfg : f.comp g = LinearMap.id) :
    (ker dA₁ ⧸ (range dA₀).comap (ker dA₁).subtype) ≃ₗ[R]
      (ker dB₁ ⧸ (range dB₀).comap (ker dB₁).subtype) :=
  let SA := (range dA₀).comap (ker dA₁).subtype; let SB := (range dB₀).comap (ker dB₁).subtype
  LinearEquiv.ofLinearMap
    (Submodule.mapQ SA SB (kerMap f f₁ hf1) fun _ ⟨a, ha⟩ ↦
      ⟨f₀ a, (congr_fun hf0.symm a).trans (congrArg f ha)⟩)
    (Submodule.mapQ SB SA (kerMap g g₁ hg1) fun _ ⟨b, hb⟩ ↦
      ⟨g₀ b, (congr_fun hg0.symm b).trans (congrArg g hb)⟩)
    (LinearMap.ext fun z ↦ Submodule.Quotient.induction_on SB z fun y ↦
      (Submodule.Quotient.eq SB).mpr ⟨0, by
        dsimp [kerMap]; rw [map_zero, eq_comm, sub_eq_zero]; simpa using congr_fun hfg y.val⟩)
    (LinearMap.ext fun z ↦ Submodule.Quotient.induction_on SA z fun x ↦
      (Submodule.Quotient.eq SA).mpr ⟨hA x.val, by
        dsimp [kerMap]; simpa [mem_ker.mp x.property] using (congr_fun hgf x.val).symm⟩)
variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
/-- Concrete `q`-th discrete Morse homology module `H_q^V(K; R)`. -/
abbrev MorseHomology (V : Set K.FacePair) (R : Type v) [Ring R] (q : ℕ) : Type (max u v) :=
  ker (K.morseOutBoundary V R q) ⧸
    (range (K.morseBoundary V R q)).comap (ker (K.morseOutBoundary V R q)).subtype

/-- Concrete `q`-th discrete Morse cohomology module `H^{V, q}(K; R)`. -/
abbrev MorseCohomology (V : Set K.FacePair) (R : Type v) [Ring R] (q : ℕ) : Type (max u v) :=
  ker (K.morseCoboundary V R q) ⧸
    (range (K.morseInCoboundary V R q)).comap (ker (K.morseCoboundary V R q)).subtype
variable [Finite ι]
private instance instFiniteOrderedPrevCell : (q : ℕ) → Finite (K.OrderedPrevCell q)
  | 0 => inferInstanceAs (Finite PEmpty) | m + 1 => inferInstanceAs (Finite (K.RealizationCell m))

private instance instFiniteMorsePrevCell (V) : (q : ℕ) → Finite (K.MorsePrevCell V q)
  | 0 => inferInstanceAs (Finite PEmpty) | m +
    1 => inferInstanceAs (Finite (K.FieldCriticalCell V m))

private theorem trMap_bd (R : Type v) [Ring R] (m : ℕ) :
    trMap R (boundary (K := K) ℤ m) = K.transposeCoboundary R m := lmap_ext fun τ σ ↦ by
  rw [trMap_single, one_mul, transposeCoboundary_single_one, transposeCoboundaryCell_apply,
    σ.boundary_single_one_apply ℤ τ, ← RealizationCell.intIncidence_def, σ.intCast_intIncidence R]

private theorem trMap_outBd (R : Type v) [Ring R] :
    (q : ℕ) → trMap R (K.orderedOutBoundary ℤ q) = K.transposeInCoboundary R q
  | 0 => lmap_ext fun x ↦ PEmpty.elim x | m + 1 => K.trMap_bd R m

private theorem trMap_morseOutBd {V : Set K.FacePair} (hV : K.IsGradientVectorField V) (R : Type v)
    [Ring R] : (q : ℕ) → trMap R (K.morseOutBoundary V ℤ q) = K.morseInCoboundary V R q
  | 0 => lmap_ext fun x ↦ PEmpty.elim x | m + 1 => K.trMap_morseBd R hV m

/-- Forman's stabilized flow projection `p_q = \mathrm{restrict}_q ∘ Φ_q^{|K|}`. -/
@[expose] def morseFlowProjection (V : Set K.FacePair) (R : Type v) [Ring R] (q : ℕ) :
    OrderedSimplicialChain K R q →ₗ[R] K.DiscreteMorseChain V R q :=
  (K.morseRestrict V R q).comp (K.morseFlowMap V R q ^ Nat.card (Face K))
section ProjProps
variable (V : Set K.FacePair) (R : Type v) [Ring R]
theorem morseFlowProjection_comp_morseFlowInclusion (hV : K.IsGradientVectorField V)
    (q : ℕ) : (K.morseFlowProjection V R q).comp (K.morseFlowInclusion V R q) = LinearMap.id :=
  LinearMap.ext fun c ↦ by simp only [morseFlowProjection, coe_comp, Function.comp_apply,
    K.flowMap_pow_incl R hV]; exact congr_fun (K.morseRestrict_comp_morseFlowInclusion R q) c

/-- Composing `morseFlowInclusion` with `morseFlowProjection` yields `morseFlowMap ^ (2 * |K|)`. -/
theorem morseFlowInclusion_comp_morseFlowProjection (hV : K.IsGradientVectorField V) (q : ℕ) :
    (K.morseFlowInclusion V R q).comp (K.morseFlowProjection V R q) =
      K.morseFlowMap V R q ^ (2 * Nat.card (Face K)) := LinearMap.ext fun x ↦ by
  have hle := Nat.card_le_card_of_injective (α := K.RealizationCell q) _ Subtype.val_injective
  simp only [morseFlowProjection, coe_comp, Function.comp_apply, two_mul, pow_add,
    mul_apply_eq_comp]; exact (K.flowMap_pow_eq_incl R hV hle fun _ _ hp ↦
    K.morseFlowMap_pow_apply_eq_zero_of_mem_left R hV hle x hp).symm

/-- Forman's stabilized flow projection is a chain map: `∂_m^V ∘ p_{m + 1} = p_m ∘ ∂_m`. -/
theorem morseBoundary_comp_morseFlowProjection (hV : K.IsGradientVectorField V) (m : ℕ) :
    (K.morseBoundary V R m).comp (K.morseFlowProjection V R (m + 1)) =
      (K.morseFlowProjection V R m).comp (boundary R m) := K.eq_of_incl_comp R <| by
  rw [← comp_assoc, ← K.boundary_comp_morseFlowInclusion R hV m, comp_assoc,
    K.morseFlowInclusion_comp_morseFlowProjection V R hV (m + 1), ← comp_assoc,
    K.morseFlowInclusion_comp_morseFlowProjection V R hV m, K.bd_comp_flowMap_pow]

private def prevIncl : (q : ℕ) → K.MorsePrevChain V R q →ₗ[R] K.OrderedPrevChain R q
  | 0 => 0 | m + 1 => K.morseFlowInclusion V R m

private def prevProj : (q : ℕ) → K.OrderedPrevChain R q →ₗ[R] K.MorsePrevChain V R q
  | 0 => 0 | m + 1 => K.morseFlowProjection V R m

private theorem outBd_comp_incl (hV : K.IsGradientVectorField V) :
    (q : ℕ) → (K.orderedOutBoundary R q).comp (K.morseFlowInclusion V R q) =
      (K.prevIncl V R q).comp (K.morseOutBoundary V R q)
  | 0 => rfl | m + 1 => K.boundary_comp_morseFlowInclusion R hV m

private theorem morseOutBd_comp_proj (hV : K.IsGradientVectorField V) :
    (q : ℕ) → (K.morseOutBoundary V R q).comp (K.morseFlowProjection V R q) =
      (K.prevProj V R q).comp (K.orderedOutBoundary R q)
  | 0 => rfl | m + 1 => K.morseBoundary_comp_morseFlowProjection V R hV m
end ProjProps
section Complexes
variable (V : Set K.FacePair) (hV : K.IsGradientVectorField V) (R : Type v) [Ring R]
/-- Categorical discrete Morse chain complex `(C_•^V(K; R), ∂_•^V)` in `ModuleCat.{max u v} R`. -/
@[expose] def morseChainComplex : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun q ↦ ModuleCat.of R (K.DiscreteMorseChain V R q))
    (fun q ↦ ModuleCat.ofHom (K.morseBoundary V R q)) fun q ↦ by
      rw [← ModuleCat.ofHom_comp, K.morseBoundary_comp_morseBoundary R hV q]; rfl

@[simp, grind =] theorem morseChainComplex_X (q : ℕ) :
    (K.morseChainComplex V hV R).X q = ModuleCat.of R (K.DiscreteMorseChain V R q) := rfl

@[simp, grind =] theorem morseChainComplex_d (q : ℕ) : (K.morseChainComplex V hV R).d (q + 1) q =
    ModuleCat.ofHom (K.morseBoundary V R q) := by simp only [morseChainComplex, ChainComplex.of_d]

/-- Canonical `R`-linear isomorphism between `morseChainComplex` homology and `MorseHomology`. -/
def morseChainComplexHomologyEquiv : (q : ℕ) →
    ((K.morseChainComplex V hV R).homology q : Type (max u v)) ≃ₗ[R] K.MorseHomology V R q
  | 0 => scHomologyEquiv _ 1 0 0 (by simp) (by simp) _ _
      (by rw [HomologicalComplex.shape _ 0 0 (by simp), ModuleCat.hom_zero]; ext
          simp only [morseOutBoundary_zero]; erw [mem_ker, mem_ker]; exact iff_of_true rfl rfl)
      (by simp; rfl)
  | q + 1 => scHomologyEquiv _ (q + 2) (q + 1) q (by simp) (by simp) _ _
      (by simp; rfl) (by simp; rfl)

/-- Categorical discrete Morse cochain complex `(C_V^•(K; R), δ_V^•)` in `ModuleCat.{max u v} R`. -/
@[expose] def morseCochainComplex : CochainComplex (ModuleCat.{max u v} R) ℕ :=
  CochainComplex.of (fun q ↦ ModuleCat.of R (K.DiscreteMorseChain V R q))
    (fun q ↦ ModuleCat.ofHom (K.morseCoboundary V R q)) fun q ↦ by
      rw [← ModuleCat.ofHom_comp, K.morseCoboundary_comp_morseCoboundary R hV q]; rfl

@[simp, grind =] theorem morseCochainComplex_X (q : ℕ) :
    (K.morseCochainComplex V hV R).X q = ModuleCat.of R (K.DiscreteMorseChain V R q) := rfl

@[simp, grind =] theorem morseCochainComplex_d (q : ℕ) :
    (K.morseCochainComplex V hV R).d q (q + 1) = ModuleCat.ofHom (K.morseCoboundary V R q) := by
  simp only [morseCochainComplex, CochainComplex.of_d]

/-- Canonical `R`-linear isomorphism for `morseCochainComplex` cohomology. -/
def morseCochainComplexCohomologyEquiv : (q : ℕ) →
    ((K.morseCochainComplex V hV R).homology q : Type (max u v)) ≃ₗ[R] K.MorseCohomology V R q
  | 0 => scHomologyEquiv _ 0 0 1 ((ComplexShape.up ℕ).prev_eq_self' 0 (by simp)) (by simp) _ _
      (by simp; rfl) (by rw [HomologicalComplex.shape _ 0 0 (by simp), ModuleCat.hom_zero]
                         ext; simp only [morseInCoboundary_zero]; erw [mem_range, mem_range]
                         exact ⟨fun ⟨_, h⟩ ↦ ⟨0, h⟩, fun ⟨_, h⟩ ↦ ⟨0, h⟩⟩)
  | q + 1 => scHomologyEquiv _ q (q + 1) (q + 2) (by simp) (by simp) _ _
      (by simp; rfl) (by simp; rfl)

/-- Forman's discrete Morse homology theorem: `H_q(K; R) ≃ₗ[R] H_q^V(K; R)` over any ring `R`. -/
def simplicialHomologyMorseEquiv (q : ℕ) : K.SimplicialHomology R q ≃ₗ[R] K.MorseHomology V R q :=
  retractEquiv (K.morseFlowProjection V R q) (K.morseFlowInclusion V R q)
    (K.flowHtpy V R q (2 * Nat.card (Face K))) (K.prevHtpy V R q (2 * Nat.card (Face K)))
    (K.morseOutBd_comp_proj V R hV q) (K.outBd_comp_incl V R hV q)
    (K.morseBoundary_comp_morseFlowProjection V R hV q).symm
    (K.boundary_comp_morseFlowInclusion R hV q).symm
    ((congrArg (· - LinearMap.id) (K.morseFlowInclusion_comp_morseFlowProjection V R hV q)).trans
      (K.flowMap_pow_sub_id V R (2 * Nat.card (Face K)) q))
    (K.morseFlowProjection_comp_morseFlowInclusion V R hV q)

/-- Forman's discrete Morse cohomology theorem: `H^q(K; R) ≃ₗ[R] H^{V, q}(K; R)`. -/
def simplicialCohomologyMorseEquiv (q : ℕ) :
    K.TransposeSimplicialCohomology R q ≃ₗ[R] K.MorseCohomology V R q :=
  retractEquiv (trMap R (K.morseFlowInclusion V ℤ q)) (trMap R (K.morseFlowProjection V ℤ q))
    (trMap R (K.prevHtpy V ℤ q (2 * Nat.card (Face K))))
    (trMap R (K.flowHtpy V ℤ q (2 * Nat.card (Face K))))
    (by rw [← K.trMap_morseBd R hV q, ← K.trMap_bd R q, ← trMap_comp, ← trMap_comp,
      K.boundary_comp_morseFlowInclusion ℤ hV q])
    (by rw [← K.trMap_bd R q, ← K.trMap_morseBd R hV q, ← trMap_comp, ← trMap_comp,
      K.morseBoundary_comp_morseFlowProjection V ℤ hV q])
    (by rw [← K.trMap_outBd R q, ← K.trMap_morseOutBd hV R q, ← trMap_comp, ← trMap_comp,
      K.outBd_comp_incl V ℤ hV q])
    (by rw [← K.trMap_morseOutBd hV R q, ← K.trMap_outBd R q, ← trMap_comp, ← trMap_comp,
      K.morseOutBd_comp_proj V ℤ hV q])
    (by have hc := congrArg (trMap R) ((congrArg (· - LinearMap.id)
          (K.morseFlowInclusion_comp_morseFlowProjection V ℤ hV q)).trans
          (K.flowMap_pow_sub_id V ℤ (2 * Nat.card (Face K)) q))
        rw [map_sub, trMap_id, trMap_comp, map_add, trMap_comp, trMap_comp, K.trMap_outBd,
          K.trMap_bd] at hc; exact hc.trans (add_comm _ _))
    (by rw [← trMap_comp, K.morseFlowProjection_comp_morseFlowInclusion V ℤ hV q, trMap_id])
end Complexes
/-- Empty-field sanity isomorphism identifying `∅`-Morse homology with simplicial homology. -/
def morseHomologyEmptyEquiv (R : Type v) [Ring R] (q : ℕ) :
    K.MorseHomology ∅ R q ≃ₗ[R] K.SimplicialHomology R q :=
  (K.simplicialHomologyMorseEquiv ∅ K.isGradientVectorField_empty R q).symm

/-- Empty-field sanity isomorphism identifying `∅`-Morse cohomology with simplicial cohomology. -/
def morseCohomologyEmptyEquiv (R : Type v) [Ring R] (q : ℕ) :
    K.MorseCohomology ∅ R q ≃ₗ[R] K.TransposeSimplicialCohomology R q :=
  (K.simplicialCohomologyMorseEquiv ∅ K.isGradientVectorField_empty R q).symm
end HomologyEquiv
end AbstractSimplicialComplex
